/* Part of the scoped inference service. See tcalc_inference.c and reference/LICENSE. */
tc_call_report tc_run_admission(tr_state *state, const tc_call_rule *rules,
                                size_t nrules, uint32_t judgment, tr_term input,
                                size_t work, const tr_firing_ext *authority) {
  return tc_run_admission_with(state, rules, nrules, judgment, input, work, authority, NULL, 0);
}

static bool same_map_cell(tr_ctx *ctx, tr_term atom, tr_term other) {
  return tr_term_kind(ctx, other) == TR_APP && tr_term_arity(ctx, other) == 2 &&
    tr_term_symbol(ctx, atom) == tr_term_symbol(ctx, other) &&
    tr_term_arg(ctx, atom, 0) == tr_term_arg(ctx, other, 0);
}

/* Prepare an occurrence firing for an ordered sequence of map puts. Its
 * receipts retain the explicit read roles and the implicit replacements. */
static bool prepare_map_makes(tr_state *state, const tc_call_rule *rule,
                              tr_make *makes, size_t *nmakes, uint32_t *spaces,
                              tr_use *takes, size_t *ntakes, tc_call_commit *receipt) {
  size_t count = *nmakes;
  if (!rule->map_makes || rule->nmap_makes > count) return false;
  tr_ctx *ctx = tr_state_ctx(state);
  for (size_t i = 0; i < rule->nmap_makes; ++i) {
    uint32_t position = rule->map_makes[i];
    if (position >= count || (i && position <= rule->map_makes[i - 1])) return false;
    tr_term atom = makes[position].label;
    if (tr_term_kind(ctx, atom) != TR_APP || tr_term_arity(ctx, atom) != 2) return false;
  }
  for (size_t i = 0; i < rule->nmap_makes; ++i) {
    uint32_t position = rule->map_makes[i];
    tr_term atom = makes[position].label;
    uint32_t space = spaces ? spaces[position] : TR_SPACE_DEFAULT;
    for (size_t j = i + 1; j < rule->nmap_makes; ++j) {
      uint32_t later = rule->map_makes[j];
      if ((!spaces || spaces[later] == space) && same_map_cell(ctx, atom, makes[later].label)) {
        /* Intermediate writes are internal to the atomic commit. */
        makes[position].label = TR_NONE;
        break;
      }
    }
    if (makes[position].label == TR_NONE) continue;

    tr_occ selected = 0;
    tr_term old = TR_NONE, candidate;
    tr_matches search = {0};
    for (tr_occ id; (id = tr_next_entry(state, atom, &search, &candidate));) {
      uint32_t actual_space;
      if (!same_map_cell(ctx, atom, candidate) ||
          !tr_occ_space(state, id, &actual_space) || actual_space != space) continue;
      if (selected) return false;
      selected = id;
      old = candidate;
    }
    if (!selected) continue;
    bool already_taken = false;
    for (size_t t = 0; t < rule->ntakes; ++t)
      if (takes[t].occ == selected) { already_taken = true; break; }
    if (!already_taken) {
      takes[(*ntakes)++] = (tr_use){old, selected};
      receipt->replaced[receipt->nreplaced++] = selected;
    }
  }
  size_t retained = 0;
  for (size_t i = 0; i < count; ++i) {
    if (makes[i].label == TR_NONE) continue;
    makes[retained] = makes[i];
    if (spaces) spaces[retained] = spaces[i];
    ++retained;
  }
  *nmakes = retained;
  return true;
}

/* What a command adds to a store that is a set: each atom once, and none that is there and not taken. */
static size_t makes_in_set(const TcInputViews *views, tr_make *makes, size_t nmakes, const tr_use *takes, size_t ntakes) {
  size_t kept = 0;
  for (size_t i = 0; i < nmakes; ++i) {
    tr_occ at = views->held(views->data, makes[i].label);
    for (size_t t = 0; at && t < ntakes; ++t)
      if (takes[t].occ == at) at = 0;
    bool there = at != 0;
    for (size_t j = 0; !there && j < kept; ++j) there = makes[j].label == makes[i].label;
    if (!there) makes[kept++] = makes[i];
  }
  return kept;
}

struct tc_prepared_admission {
  uintptr_t owner;
  tr_state_cut entry;
  tr_firing firing;
  tr_firing_ext authority;
  bool use_authority, finished;
  bool (*version)(void *, uint64_t *);
  void *version_data;
  uint64_t source_version;
  size_t explicit_takes;
  tc_call_commit receipt;
};

static tc_admission_status admission_status(tr_verdict verdict) {
  switch (verdict) {
  case TR_ADMITTED: return TC_ADMISSION_PUBLISHED;
  case TR_REFUSED: return TC_ADMISSION_REFUSED;
  case TR_NO_VERDICT: return TC_ADMISSION_UNAVAILABLE;
  case TR_BUDGET_EXHAUSTED: return TC_ADMISSION_EXHAUSTED;
  }
  return TC_ADMISSION_UNAVAILABLE;
}

static bool matching_cut(tr_state_cut captured, tr_state_cut live) {
  return captured.lifetime == live.lifetime && captured.revision == live.revision && captured.settings == live.settings;
}

static tc_admission_status check_source_version(bool (*read)(void *, uint64_t *), void *data, uint64_t captured) {
  if (!read) return TC_ADMISSION_PREPARED;
  uint64_t active;
  if (!read(data, &active) || active == UINT64_MAX) return TC_ADMISSION_UNAVAILABLE;
  return active == captured ? TC_ADMISSION_PREPARED : TC_ADMISSION_STALE;
}

static tc_admission_status prepare_admission(tr_state *state, const tc_call_rule *rules,
                                             size_t nrules, uint32_t judgment, tr_term input,
                                             size_t work, const tc_admission_options *options, TcInputViews views,
                                             tc_prepared_admission *pending, tc_call_report *report,
                                             TcDerivationScopes *scopes) {
  *pending = (tc_prepared_admission){0};
  if (report) *report = (tc_call_report){.verdict = TR_NO_VERDICT};
  if (scopes) *scopes = (TcDerivationScopes){0};
  if (!state || !report) return TC_ADMISSION_UNAVAILABLE;
  const tc_admission_options defaults = {0};
  if (!options) options = &defaults;
  tr_state_cut cut = tr_state_capture(state);
  uint64_t version = 0;
  if (!cut.lifetime || (options->version &&
      (!options->version(options->version_data, &version) || version == UINT64_MAX)))
    return TC_ADMISSION_UNAVAILABLE;

  const tr_firing_ext *authority = options->authority;
  *report = run_calls(state, rules, nrules, judgment, input, NULL, 0, work, authority,
                      options->providers, options->nproviders, &options->formation, views, scopes);
  if (!matching_cut(cut, tr_state_capture(state))) return TC_ADMISSION_STALE;
  tc_admission_status source = check_source_version(options->version, options->version_data, version);
  if (source != TC_ADMISSION_PREPARED) return source;
  if (report->verdict != TR_ADMITTED) return admission_status(report->verdict);
  if (report->nanswers != 1) return TC_ADMISSION_UNAVAILABLE;
  const tc_call_evidence *proof = &report->evidence[report->answers[0] - 1];
  if (proof->assumed || proof->rule >= nrules) return TC_ADMISSION_REFUSED;
  const tc_call_rule *rule = &rules[proof->rule];
  tr_ctx *ctx = tr_state_ctx(state);
  if (!rule->admission || rule->ntakes > proof->nreads || tr_term_kind(ctx, proof->output) != TR_APP)
    return TC_ADMISSION_REFUSED;
  size_t nmakes = tr_term_arity(ctx, proof->output);
  if (rule->nmap_makes > nmakes || proof->nreads >= SIZE_MAX - rule->nmap_makes)
    return TC_ADMISSION_REFUSED;
  tr_use *uses = resize(NULL, proof->nreads + rule->nmap_makes + 1, sizeof *uses);
  tr_use *reads = uses + rule->ntakes + rule->nmap_makes;
  tr_make *makes = resize(NULL, nmakes + 1, sizeof *makes);
  uint32_t *spaces = NULL;
  tr_firing_ext final = authority ? *authority : (tr_firing_ext){0};
  if (final.make_spaces) {
    spaces = resize(NULL, nmakes + 1, sizeof *spaces);
    memcpy(spaces, final.make_spaces, nmakes * sizeof *spaces);
    final.make_spaces = spaces;
  }
  /* The selected firing is ground and carries no caller-supplied guards. */
  final.guards = NULL;
  final.local_levels = final.fresh_levels = NULL;
  if (rule->reads_from_entry) final.allow_read_of_taken = true;
  tc_call_commit receipt = {.before = cut.revision};
  bool present = true;
  for (size_t i = 0; i < proof->nreads; ++i) {
    tr_term label;
    if (!tr_present(state, proof->reads[i], &label)) { present = false; break; }
    tr_use use = {label, proof->reads[i]};
    if (i < rule->ntakes) uses[i] = use;
    else reads[i - rule->ntakes] = use;
  }
  for (size_t i = 0; i < nmakes; ++i) makes[i] = (tr_make){.label = tr_term_arg(ctx, proof->output, (uint32_t)i)};
  size_t ntakes = rule->ntakes, nreads = proof->nreads - rule->ntakes;
  if (present && rule->nmap_makes) {
    receipt.replaced = resize(NULL, rule->nmap_makes, sizeof *receipt.replaced);
    present = prepare_map_makes(state, rule, makes, &nmakes, spaces, uses, &ntakes, &receipt);
    if (present && receipt.nreplaced && !final.allow_read_of_taken) {
      /* A map put may displace a cell cited by a synchronous read. It
       * cannot change the caller's authority over its explicit takes. */
      for (size_t r = 0; r < nreads; ++r)
        for (size_t t = 0; t < rule->ntakes; ++t)
          if (reads[r].occ == uses[t].occ) present = false;
      final.allow_read_of_taken = true;
    }
  }
  if (present && views.held && !spaces) nmakes = makes_in_set(&views, makes, nmakes, uses, ntakes);
  if (!present) {
    free(receipt.replaced);
    free(spaces);
    free(uses);
    free(makes);
    return TC_ADMISSION_REFUSED;
  }
  *pending = (tc_prepared_admission){
    .owner = (uintptr_t)state, .entry = cut, .explicit_takes = rule->ntakes,
    .firing = {.takes = uses, .ntakes = ntakes, .reads = reads, .nreads = nreads, .makes = makes, .nmakes = nmakes},
    .authority = final, .use_authority = authority || rule->nmap_makes || rule->reads_from_entry,
    .version = options->version, .version_data = options->version_data, .source_version = version,
    .receipt = receipt
  };
  return TC_ADMISSION_PREPARED;
}

tc_admission_status tc_prepare_admission_with_views(tr_state *state, const tc_call_rule *rules,
                                                    size_t nrules, uint32_t judgment, tr_term input,
                                                    size_t work, const tc_admission_options *options,
                                                    TcInputViews views, tc_prepared_admission **proposal,
                                                    tc_call_report *report, TcDerivationScopes *scopes) {
  if (!proposal) {
    if (report) *report = (tc_call_report){.verdict = TR_NO_VERDICT};
    if (scopes) *scopes = (TcDerivationScopes){0};
    return TC_ADMISSION_UNAVAILABLE;
  }
  *proposal = NULL;
  tc_prepared_admission pending;
  tc_admission_status status = prepare_admission(state, rules, nrules, judgment, input, work, options, views,
                                                 &pending, report, scopes);
  if (status == TC_ADMISSION_PREPARED) {
    *proposal = resize(NULL, 1, sizeof pending);
    **proposal = pending;
  }
  return status;
}

tc_admission_status tc_prepare_admission(tr_state *state, const tc_call_rule *rules,
                                        size_t nrules, uint32_t judgment, tr_term input,
                                        size_t work, const tc_admission_options *options,
                                        tc_prepared_admission **proposal, tc_call_report *report) {
  return tc_prepare_admission_with_views(state, rules, nrules, judgment, input, work, options, (TcInputViews){0},
                                         proposal, report, NULL);
}

bool tc_admission_inspect(const tc_prepared_admission *proposal, tc_admission_view *view) {
  if (!proposal || !view || proposal->finished) return false;
  *view = (tc_admission_view){.entry = proposal->entry, .firing = proposal->firing,
    .make_spaces = proposal->authority.make_spaces, .explicit_takes = proposal->explicit_takes,
    .replaced = proposal->receipt.replaced, .nreplaced = proposal->receipt.nreplaced};
  return true;
}

static tc_admission_status current_admission(const tr_state *state, const tc_prepared_admission *proposal) {
  if (!matching_cut(proposal->entry, tr_state_capture(state))) return TC_ADMISSION_STALE;
  tc_admission_status source = check_source_version(proposal->version, proposal->version_data, proposal->source_version);
  if (source != TC_ADMISSION_PREPARED) return source;
  return matching_cut(proposal->entry, tr_state_capture(state)) ? TC_ADMISSION_PREPARED : TC_ADMISSION_STALE;
}

tc_admission_status tc_check_admission(tr_state *state, const tc_prepared_admission *proposal) {
  if (!state || !proposal || proposal->finished || proposal->owner != (uintptr_t)state)
    return TC_ADMISSION_UNAVAILABLE;
  tc_admission_status current = current_admission(state, proposal);
  if (current != TC_ADMISSION_PREPARED) return current;
  const tr_firing_ext *authority = proposal->use_authority ? &proposal->authority : NULL;
  tr_verdict verdict = tr_admits_ext(state, &proposal->firing, authority, NULL);
  current = current_admission(state, proposal);
  if (current != TC_ADMISSION_PREPARED || verdict == TR_ADMITTED) return current;
  return admission_status(verdict);
}

tc_admission_status tc_publish_admission(tr_state *state, tc_prepared_admission *proposal,
                                        tr_verdict review, tc_call_commit *receipt) {
  if (receipt) *receipt = (tc_call_commit){0};
  if (!state || !proposal || proposal->finished || proposal->owner != (uintptr_t)state)
    return TC_ADMISSION_UNAVAILABLE;
  proposal->finished = true;
  if (review != TR_ADMITTED) return admission_status(review);
  tc_admission_status source = current_admission(state, proposal);
  if (source != TC_ADMISSION_PREPARED) return source;

  size_t nmakes = proposal->firing.nmakes;
  if (receipt && nmakes) proposal->receipt.made = resize(NULL, nmakes, sizeof *proposal->receipt.made);
  tr_result effect = {.made = proposal->receipt.made};
  const tr_firing_ext *authority = proposal->use_authority ? &proposal->authority : NULL;
  tr_verdict verdict = tr_fire_ext(state, &proposal->firing, authority, &effect);
  if (verdict == TR_ADMITTED && receipt) {
    proposal->receipt.after = tr_state_revision(state);
    proposal->receipt.nmade = nmakes;
    *receipt = proposal->receipt;
    proposal->receipt = (tc_call_commit){0};
  }
  return admission_status(verdict);
}

static void release_prepared_admission(tc_prepared_admission *proposal) {
  free((void *)proposal->firing.takes);
  free((void *)proposal->firing.makes);
  free((void *)proposal->authority.make_spaces);
  free(proposal->receipt.replaced);
  free(proposal->receipt.made);
}

void tc_prepared_admission_free(tc_prepared_admission *proposal) {
  if (!proposal) return;
  release_prepared_admission(proposal);
  free(proposal);
}

tc_call_report tc_run_admission_with(tr_state *state, const tc_call_rule *rules,
                                     size_t nrules, uint32_t judgment, tr_term input,
                                     size_t work, const tr_firing_ext *authority,
                                     const tc_call_provider *providers, size_t nproviders) {
  tc_admission_options options = {.authority = authority, .providers = providers, .nproviders = nproviders};
  tc_prepared_admission proposal;
  tc_call_report report;
  tc_admission_status status = prepare_admission(state, rules, nrules, judgment, input, work, &options,
                                                 (TcInputViews){0}, &proposal, &report, NULL);
  if (status == TC_ADMISSION_PREPARED)
    status = tc_publish_admission(state, &proposal, TR_ADMITTED, &report.commit);
  release_prepared_admission(&proposal);
  switch (status) {
  case TC_ADMISSION_PUBLISHED: report.verdict = TR_ADMITTED; break;
  case TC_ADMISSION_REFUSED: report.verdict = TR_REFUSED; break;
  case TC_ADMISSION_EXHAUSTED: report.verdict = TR_BUDGET_EXHAUSTED; break;
  default: report.verdict = TR_NO_VERDICT; break;
  }
  return report;
}
