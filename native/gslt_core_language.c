#define _XOPEN_SOURCE 700

/*
 * GSLT core: Language definitions: manifests, locks, digests and the artifacts a
 * language loads (compiled cursor, extensions, proof machines, source and
 * result languages); refusals; admission of a transform's source term.
 */

#include "native/gslt_core_internal.h"

bool langdef_set_error(char *buffer, size_t size,
                              const char *format, ...) {
    va_list arguments;
    if (buffer && size > 0u) {
        va_start(arguments, format);
        (void)vsnprintf(buffer, size, format, arguments);
        va_end(arguments);
    }
    return false;
}

void gslt_core_refusal_clear(GsltCoreRefusal *refusal) {
    if (!refusal)
        return;
    refusal->code = GSLT_CORE_REFUSAL_NONE;
    refusal->message[0] = '\0';
}

Atom *gslt_core_refuse(GsltCoreRefusal *refusal, GsltCoreRefusalCode code,
                       const char *message) {
    if (refusal) {
        refusal->code = code;
        (void)snprintf(refusal->message, sizeof(refusal->message), "%s",
                       message ? message : "");
    }
    return NULL;
}

const char *gslt_core_refusal_code_name(GsltCoreRefusalCode code) {
    switch (code) {
    case GSLT_CORE_REFUSAL_NONE: return "none";
    case GSLT_CORE_REFUSAL_REQUEST: return "request";
    case GSLT_CORE_REFUSAL_RESOURCE: return "resource";
    case GSLT_CORE_REFUSAL_FAILED: return "failed";
    }
    return "unknown";
}

#ifndef CETTA_LANGDEF_ARTIFACT_ONLY
uint64_t langdef_source_work_limit(size_t source_len) {
    if (source_len >
        (UINT64_MAX - LANGDEF_MINIMUM_WORK_LIMIT) /
            LANGDEF_WORK_PER_SOURCE_BYTE)
        return UINT64_MAX;
    return LANGDEF_MINIMUM_WORK_LIMIT +
           (uint64_t)source_len * LANGDEF_WORK_PER_SOURCE_BYTE;
}

uint32_t langdef_source_work_limit_u32(size_t source_len) {
    uint64_t limit = langdef_source_work_limit(source_len);
    return limit > UINT32_MAX ? UINT32_MAX : (uint32_t)limit;
}

#endif
bool cetta_langdef_text_arg(Atom *atom, const char **out) {
    if (!atom || !out)
        return false;
    if (atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_STRING) {
        /* A C text cannot hold NUL: such a string is refused, not cut. */
        if (memchr(atom->ground.sval, '\0', atom->ground.slen))
            return false;
        *out = atom->ground.sval;
        return true;
    }
    if (atom->kind == ATOM_SYMBOL) {
        *out = atom_name_cstr(atom);
        return *out && strlen(*out) == symbol_len(g_symbols, atom_symbol_current_id(atom));
    }
    return false;
}

bool cetta_langdef_expr_head(const Atom *atom, const char *head,
                             CettaExprLen arity) {
    return atom && atom->kind == ATOM_EXPR &&
           atom->expr.len == arity + 1u &&
           atom_is_symbol(atom->expr.elems[0], head);
}

static char *langdef_text_dup(const char *text) {
    size_t len;
    char *copy;
    if (!text)
        return NULL;
    len = strlen(text);
    copy = malloc(len + 1u);
    if (copy)
        memcpy(copy, text, len + 1u);
    return copy;
}

bool cetta_langdef_slurp(const char *path, uint8_t **bytes_out,
                         size_t *len_out, char *error, size_t error_size) {
    FILE *stream = NULL;
    uint8_t *bytes = NULL;
    long end;
    size_t len;
    bool ok = false;

    if (!path || !bytes_out || !len_out)
        return langdef_set_error(error, error_size, "invalid file request");
    stream = fopen(path, "rb");
    if (!stream)
        return langdef_set_error(error, error_size,
                                 "cannot open %s: %s", path,
                                 strerror(errno));
    if (fseek(stream, 0, SEEK_END) != 0 || (end = ftell(stream)) < 0 ||
        fseek(stream, 0, SEEK_SET) != 0) {
        langdef_set_error(error, error_size, "cannot size %s", path);
        goto done;
    }
    len = (size_t)end;
    if ((long)len != end) {
        langdef_set_error(error, error_size, "file is too large: %s", path);
        goto done;
    }
    bytes = malloc(len + 1u);
    if (!bytes) {
        langdef_set_error(error, error_size, "out of memory reading %s", path);
        goto done;
    }
    if (len > 0u && fread(bytes, 1u, len, stream) != len) {
        langdef_set_error(error, error_size, "cannot read %s", path);
        goto done;
    }
    bytes[len] = 0u;
    *bytes_out = bytes;
    *len_out = len;
    bytes = NULL;
    ok = true;

done:
    free(bytes);
    fclose(stream);
    return ok;
}

bool cetta_langdef_sha256_file(const char *path, char digest[65],
                               char *error, size_t error_size) {
    uint8_t *bytes = NULL;
    size_t len = 0u;
    bool ok = cetta_langdef_slurp(path, &bytes, &len, error, error_size);
    if (ok)
        cetta_native_sha256_hex(bytes, len, digest);
    free(bytes);
    return ok;
}

bool cetta_langdef_compiled_cursor_source_sha256(const char *path,
                                                 char digest[65],
                                                 char *error,
                                                 size_t error_size) {
    uint8_t *bytes = NULL;
    size_t len = 0u;
    if (!cetta_langdef_slurp(path, &bytes, &len, error, error_size))
        return false;
    const size_t marker_len = sizeof(CETTA_LANGDEF_COMPILED_SOURCE_MARKER_V1) - 1u;
    bool found = false, ok = true;
    for (size_t at = 0u; ok && at + marker_len + 64u <= len; at++) {
        if (bytes[at] != (uint8_t)'c' ||
            memcmp(bytes + at, CETTA_LANGDEF_COMPILED_SOURCE_MARKER_V1,
                   marker_len) != 0)
            continue;
        const uint8_t *hex = bytes + at + marker_len;
        for (size_t index = 0u; ok && index < 64u; index++)
            ok = (hex[index] >= '0' && hex[index] <= '9') ||
                 (hex[index] >= 'a' && hex[index] <= 'f');
        /* Every copy of the marker gives one digest. */
        if (ok && found)
            ok = memcmp(digest, hex, 64u) == 0;
        if (ok && !found) {
            memcpy(digest, hex, 64u);
            digest[64] = '\0';
            found = true;
        }
    }
    free(bytes);
    if (!found || !ok)
        return langdef_set_error(
            error, error_size,
            "compiled cursor does not give the digest of its source");
    return true;
}

static bool langdef_digest_text(Atom *atom, const char **out) {
    const char *text;
    size_t index;
    if (!cetta_langdef_text_arg(atom, &text) || strlen(text) != 64u)
        return false;
    for (index = 0u; index < 64u; index++) {
        if (!((text[index] >= '0' && text[index] <= '9') ||
              (text[index] >= 'a' && text[index] <= 'f')))
            return false;
    }
    *out = text;
    return true;
}

bool cetta_langdef_path_join(const char *base_file, const char *relative,
                             char output[], size_t output_size,
                             char *error, size_t error_size) {
    const char *slash;
    size_t directory_len;
    int written;
    char candidate[PATH_MAX];
    char *resolved;

    if (!base_file || !relative)
        return langdef_set_error(error, error_size, "invalid relative path");
    if (relative[0] == '/') {
        written = snprintf(candidate, sizeof(candidate), "%s", relative);
    } else {
        slash = strrchr(base_file, '/');
        directory_len = slash ? (size_t)(slash - base_file) : 1u;
        if (slash) {
            written = snprintf(candidate, sizeof(candidate), "%.*s/%s",
                               (int)directory_len, base_file, relative);
        } else {
            written = snprintf(candidate, sizeof(candidate), "./%s", relative);
        }
    }
    if (written < 0 || (size_t)written >= sizeof(candidate))
        return langdef_set_error(error, error_size, "resolved path is too long");
    resolved = realpath(candidate, NULL);
    if (!resolved)
        return langdef_set_error(error, error_size,
                                 "cannot resolve %s: %s", candidate,
                                 strerror(errno));
    if (strlen(resolved) >= output_size) {
        free(resolved);
        return langdef_set_error(error, error_size, "resolved path is too long");
    }
    strcpy(output, resolved);
    free(resolved);
    return true;
}

Atom *cetta_langdef_read_single_form(const char *path, Arena *arena,
                                     char *error, size_t error_size) {
    uint8_t *bytes = NULL;
    size_t len = 0u;
    Atom **forms = NULL;
    Atom *result = NULL;
    int count;

    if (!cetta_langdef_slurp(path, &bytes, &len, error, error_size))
        return NULL;
    if (memchr(bytes, 0, len) != NULL) {
        langdef_set_error(error, error_size, "%s contains a NUL byte", path);
        goto done;
    }
    count = parse_metta_text((const char *)bytes, arena, &forms);
    if (count != 1) {
        langdef_set_error(error, error_size,
                          "%s must contain exactly one form", path);
        goto done;
    }
    result = forms[0];

done:
    free(forms);
    free(bytes);
    return result;
}

bool cetta_langdef_manifest_parse(Atom *root, CettaLangDefManifestV1 *out,
                                  char *error, size_t error_size) {
    CettaExprIndex index;
    memset(out, 0, sizeof(*out));
    out->parser_pack_expected_closed = true;
    if (!root || root->kind != ATOM_EXPR || root->expr.len < 2u ||
        !atom_is_symbol(root->expr.elems[0], "gslt-langdef-v1")) {
        return langdef_set_error(error, error_size,
                                 "manifest root must be gslt-langdef-v1");
    }
    for (index = 1u; index < root->expr.len; index++) {
        Atom *field = root->expr.elems[index];
        const char *value;
        if (cetta_langdef_expr_head(field, "name", 1u)) {
            if (out->name || !cetta_langdef_text_arg(field->expr.elems[1], &value))
                return langdef_set_error(error, error_size,
                                         "manifest has invalid name");
            out->name = value;
        } else if (cetta_langdef_expr_head(field, "start", 1u)) {
            if (out->start)
                return langdef_set_error(error, error_size,
                                         "manifest duplicates start");
            out->start = field->expr.elems[1];
        } else if (cetta_langdef_expr_head(field, "parser-pack", 1u)) {
            if (out->pack_relative ||
                !cetta_langdef_text_arg(field->expr.elems[1], &value))
                return langdef_set_error(error, error_size,
                                         "manifest has invalid parser-pack");
            out->pack_relative = value;
        } else if (cetta_langdef_expr_head(
                       field, "parser-pack-closure", 1u)) {
            Atom *closure = field->expr.elems[1];
            if (out->parser_pack_closure_set || !closure ||
                closure->kind != ATOM_SYMBOL ||
                !(value = atom_name_cstr(closure)) ||
                (strcmp(value, "closed") != 0 &&
                 strcmp(value, "partial") != 0))
                return langdef_set_error(
                    error, error_size,
                    "manifest has invalid parser-pack-closure");
            out->parser_pack_expected_closed =
                strcmp(value, "closed") == 0;
            out->parser_pack_closure_set = true;
        } else if (cetta_langdef_expr_head(field, "lock", 1u)) {
            if (out->lock_relative ||
                !cetta_langdef_text_arg(field->expr.elems[1], &value))
                return langdef_set_error(error, error_size,
                                         "manifest has invalid lock");
            out->lock_relative = value;
        } else if (cetta_langdef_expr_head(field, "program-source", 1u)) {
            if (out->program_source_relative ||
                !cetta_langdef_text_arg(field->expr.elems[1], &value))
                return langdef_set_error(error, error_size,
                                         "manifest has invalid program-source");
            out->program_source_relative = value;
        } else if (cetta_langdef_expr_head(field, "program", 1u)) {
            if (out->program_relative ||
                !cetta_langdef_text_arg(field->expr.elems[1], &value))
                return langdef_set_error(error, error_size,
                                         "manifest has invalid program");
            out->program_relative = value;
        } else if (cetta_langdef_expr_head(field, "import-entry", 1u)) {
            Atom *entry = field->expr.elems[1];
            if (out->import_entry || !entry || entry->kind != ATOM_SYMBOL ||
                !(value = atom_name_cstr(entry)))
                return langdef_set_error(error, error_size,
                                         "manifest has invalid import-entry");
            out->import_entry = value;
        } else if (cetta_langdef_expr_head(field, "result-category", 1u)) {
            if (out->result_category ||
                !cetta_langdef_text_arg(field->expr.elems[1], &value) ||
                value[0] == '\0')
                return langdef_set_error(
                    error, error_size,
                    "manifest has invalid result-category");
            out->result_category = value;
        } else if (cetta_langdef_expr_head(field, "source-category", 1u)) {
            if (out->source_category ||
                !cetta_langdef_text_arg(field->expr.elems[1], &value) ||
                value[0] == '\0')
                return langdef_set_error(
                    error, error_size,
                    "manifest has invalid source-category");
            out->source_category = value;
        } else if (cetta_langdef_expr_head(field, "compiled-cursor", 1u)) {
            if (out->compiled_cursor_relative ||
                !cetta_langdef_text_arg(field->expr.elems[1], &value))
                return langdef_set_error(
                    error, error_size,
                    "manifest has invalid compiled-cursor");
            out->compiled_cursor_relative = value;
        } else if (cetta_langdef_expr_head(field, "source", 1u)) {
            if (out->source_len >= CETTA_LANGDEF_MAX_SOURCES ||
                !cetta_langdef_text_arg(field->expr.elems[1], &value))
                return langdef_set_error(error, error_size,
                                         "manifest has invalid source list");
            out->sources[out->source_len++] = value;
        } else if (cetta_langdef_expr_head(
                       field, "extension-source", 1u)) {
            if (out->extension_source_len >=
                    CETTA_LANGDEF_MAX_EXTENSION_SOURCES ||
                !cetta_langdef_text_arg(field->expr.elems[1], &value) ||
                value[0] == '\0')
                return langdef_set_error(
                    error, error_size,
                    "manifest has invalid extension-source list");
            for (uint32_t source_index = 0u;
                 source_index < out->extension_source_len;
                 source_index++) {
                if (strcmp(out->extension_sources[source_index], value) == 0)
                    return langdef_set_error(
                        error, error_size,
                        "manifest repeats an extension source");
            }
            out->extension_sources[out->extension_source_len++] = value;
        } else if (cetta_langdef_expr_head(
                       field, "extension-artifact", 2u)) {
            const char *role;
            const char *relative;
            if (out->extension_artifact_len >=
                    CETTA_LANGDEF_MAX_EXTENSION_ARTIFACTS ||
                !cetta_langdef_text_arg(field->expr.elems[1], &role) ||
                !cetta_langdef_text_arg(field->expr.elems[2], &relative) ||
                role[0] == '\0' || relative[0] == '\0')
                return langdef_set_error(
                    error, error_size,
                    "manifest has an invalid extension artifact");
            for (uint32_t artifact_index = 0u;
                 artifact_index < out->extension_artifact_len;
                 artifact_index++) {
                if (strcmp(out->extension_artifact_roles[artifact_index],
                           role) == 0)
                    return langdef_set_error(
                        error, error_size,
                        "manifest repeats an extension artifact role");
            }
            out->extension_artifact_roles[
                out->extension_artifact_len] = role;
            out->extension_artifact_relatives[
                out->extension_artifact_len] = relative;
            out->extension_artifact_len++;
        }
    }
    if (!out->name || !out->start || !out->pack_relative ||
        !out->lock_relative || out->source_len == 0u) {
        return langdef_set_error(error, error_size,
                                 "manifest omits name, start, parser-pack, lock, or sources");
    }
    if ((out->program_source_relative == NULL) !=
        (out->program_relative == NULL))
        return langdef_set_error(
            error, error_size,
            "manifest must pair program-source with program");
    if ((out->program_relative == NULL) != (out->import_entry == NULL))
        return langdef_set_error(
            error, error_size,
            "manifest must pair a generated program with import-entry");
    {
        bool has_source_language = false;
        bool has_result_language = false;
        uint32_t artifact_index;
        for (artifact_index = 0u;
             artifact_index < out->extension_artifact_len;
             artifact_index++) {
            if (strcmp(out->extension_artifact_roles[artifact_index],
                       "source-language-def-v1") == 0) {
                has_source_language = true;
            }
            if (strcmp(out->extension_artifact_roles[artifact_index],
                       "result-language-def-v1") == 0) {
                has_result_language = true;
                break;
            }
        }
        if (has_source_language != (out->source_category != NULL))
            return langdef_set_error(
                error, error_size,
                "manifest must pair source-language-def-v1 with source-category");
        if (has_source_language && !out->import_entry)
            return langdef_set_error(
                error, error_size,
                "source-language-def-v1 requires a generated import entry");
        if (has_result_language != (out->result_category != NULL))
            return langdef_set_error(
                error, error_size,
                "manifest must pair result-language-def-v1 with result-category");
    }
    return true;
}

bool cetta_langdef_lock_parse(Atom *root, CettaLangDefLockV1 *out,
                              char *error, size_t error_size) {
    CettaExprIndex index;
    memset(out, 0, sizeof(*out));
    if (!root || root->kind != ATOM_EXPR || root->expr.len < 2u ||
        !atom_is_symbol(root->expr.elems[0], "gslt-langdef-lock-v1")) {
        return langdef_set_error(error, error_size,
                                 "lock root must be gslt-langdef-lock-v1");
    }
    for (index = 1u; index < root->expr.len; index++) {
        Atom *field = root->expr.elems[index];
        const char **slot = NULL;
        if (cetta_langdef_expr_head(field, "manifest-sha256", 1u))
            slot = &out->manifest_sha256;
        else if (cetta_langdef_expr_head(field, "parser-pack-sha256", 1u))
            slot = &out->pack_file_sha256;
        else if (cetta_langdef_expr_head(field, "source-digest", 1u))
            slot = &out->source_digest;
        else if (cetta_langdef_expr_head(field, "compiler-digest", 1u))
            slot = &out->compiler_digest;
        else if (cetta_langdef_expr_head(field, "environment-digest", 1u))
            slot = &out->environment_digest;
        else if (cetta_langdef_expr_head(field, "pack-digest", 1u))
            slot = &out->pack_digest;
        else if (cetta_langdef_expr_head(field, "program-sha256", 1u))
            slot = &out->program_sha256;
        else if (cetta_langdef_expr_head(field,
                                         "compiled-cursor-source-sha256", 1u))
            slot = &out->compiled_cursor_source_sha256;
        else if (cetta_langdef_expr_head(field, "program-source-sha256", 2u)) {
            if (out->program_source_path || out->program_source_sha256 ||
                !cetta_langdef_text_arg(field->expr.elems[1],
                                        &out->program_source_path) ||
                !langdef_digest_text(field->expr.elems[2],
                                     &out->program_source_sha256))
                return langdef_set_error(
                    error, error_size,
                    "lock has an invalid program-source digest");
            continue;
        }
        else if (cetta_langdef_expr_head(field, "source-sha256", 2u)) {
            const char *source_path;
            const char *source_digest;
            if (out->source_len >= CETTA_LANGDEF_MAX_SOURCES ||
                !cetta_langdef_text_arg(field->expr.elems[1], &source_path) ||
                !langdef_digest_text(field->expr.elems[2], &source_digest)) {
                return langdef_set_error(error, error_size,
                                         "lock has an invalid source digest");
            }
            out->source_paths[out->source_len] = source_path;
            out->source_sha256s[out->source_len] = source_digest;
            out->source_len++;
            continue;
        }
        else if (cetta_langdef_expr_head(
                     field, "extension-source-sha256", 2u)) {
            const char *source_path;
            const char *source_digest;
            if (out->extension_source_len >=
                    CETTA_LANGDEF_MAX_EXTENSION_SOURCES ||
                !cetta_langdef_text_arg(field->expr.elems[1],
                                        &source_path) ||
                !langdef_digest_text(field->expr.elems[2],
                                     &source_digest))
                return langdef_set_error(
                    error, error_size,
                    "lock has an invalid extension-source digest");
            for (uint32_t source_index = 0u;
                 source_index < out->extension_source_len;
                 source_index++) {
                if (strcmp(out->extension_source_paths[source_index],
                           source_path) == 0)
                    return langdef_set_error(
                        error, error_size,
                        "lock repeats an extension-source digest");
            }
            out->extension_source_paths[out->extension_source_len] =
                source_path;
            out->extension_source_sha256s[out->extension_source_len] =
                source_digest;
            out->extension_source_len++;
            continue;
        }
        else if (cetta_langdef_expr_head(
                     field, "extension-artifact-sha256", 3u)) {
            const char *role;
            const char *artifact_path;
            const char *artifact_digest;
            if (out->extension_artifact_len >=
                    CETTA_LANGDEF_MAX_EXTENSION_ARTIFACTS ||
                !cetta_langdef_text_arg(field->expr.elems[1], &role) ||
                !cetta_langdef_text_arg(field->expr.elems[2],
                                        &artifact_path) ||
                !langdef_digest_text(field->expr.elems[3],
                                     &artifact_digest))
                return langdef_set_error(
                    error, error_size,
                    "lock has an invalid extension-artifact digest");
            for (uint32_t artifact_index = 0u;
                 artifact_index < out->extension_artifact_len;
                 artifact_index++) {
                if (strcmp(out->extension_artifact_roles[artifact_index],
                           role) == 0)
                    return langdef_set_error(
                        error, error_size,
                        "lock repeats an extension-artifact role");
            }
            out->extension_artifact_roles[
                out->extension_artifact_len] = role;
            out->extension_artifact_paths[
                out->extension_artifact_len] = artifact_path;
            out->extension_artifact_sha256s[
                out->extension_artifact_len] = artifact_digest;
            out->extension_artifact_len++;
            continue;
        }
        if (slot) {
            if (*slot || !langdef_digest_text(field->expr.elems[1], slot))
                return langdef_set_error(error, error_size,
                                         "lock has an invalid digest field");
        }
    }
    if (!out->manifest_sha256 || !out->pack_file_sha256 ||
        !out->source_digest || !out->compiler_digest ||
        !out->environment_digest || !out->pack_digest ||
        out->source_len == 0u) {
        return langdef_set_error(error, error_size,
                                 "lock omits a required digest");
    }
    if ((out->program_source_path == NULL) !=
            (out->program_source_sha256 == NULL) ||
        (out->program_source_path == NULL) !=
            (out->program_sha256 == NULL))
        return langdef_set_error(
            error, error_size,
            "lock has an incomplete program digest closure");
    return true;
}

void langdef_resource_free(void *raw_resource) {
    CettaLangDefV1 *resource = raw_resource;
    if (!resource)
        return;
#ifdef CETTA_LANGDEF_COMPILED_CURSOR_RUNTIME
    if (resource->proof_generated_runtime_ready) {
        const char *profile_requested =
            getenv("CETTA_LANGDEF_OSLF_PROFILE_V1");
        PPCertificateGSLTRelationalRuntimeV1Profile profile;
        if (profile_requested && profile_requested[0] != '\0' &&
            ppcertificate_gslt_relational_runtime_v1_profile(
                &resource->proof_generated_runtime, &profile)) {
            fprintf(
                stderr,
                "langdef-oslf-profile-v1 queries=%llu goals=%llu "
                "attempts=%llu matches=%llu continuations=%llu "
                "tail-reuses=%llu collections=%llu goal-roots=%llu "
                "view-goals=%llu view-attempts=%llu "
                "view-matches=%llu view-fallbacks=%llu "
                "ground-attempts=%llu ground-matches=%llu "
                "linear-attempts=%llu linear-fallbacks=%llu "
                "epoch-materializations=%llu "
                "epoch-not-admitted=%llu epoch-stale=%llu "
                "epoch-open-producer=%llu epoch-unsafe-consumer=%llu "
                "non-epoch-materialization-attempts=%llu "
                "shape-attempts=%llu shape-rejections=%llu "
                "rigid-dispatches=%llu rigid-rejections=%llu "
                "indexed-visits=%llu full-scan-visits=%llu "
                "raw-tail=%llu proven-tail=%llu "
                "deferred-shape=%llu "
                "binding-collections=%llu binding-roots=%llu "
                "binding-items-discarded=%llu trail-discarded=%llu "
                "copied=%llu reclaimed=%llu materialize=%llu "
                "match-bytes=%llu expand-bytes=%llu nodes=%llu "
                "rollback-reclaimed=%llu dense-nodes=%llu "
                "dense-materializations=%llu dense-reused=%llu "
                "dense-view-nodes=%llu dense-view-resolutions=%llu "
                "dense-view-deferrals=%llu "
                "compiled-relation-dispatches=%llu "
                "compiled-relation-matches=%llu "
                "compiled-relation-deferrals=%llu "
                "max-frames=%u max-goal-depth=%u\n",
                (unsigned long long)profile.query_executions,
                (unsigned long long)profile.stats.goals_entered,
                (unsigned long long)profile.stats.rule_attempts,
                (unsigned long long)profile.stats.rule_matches,
                (unsigned long long)profile.stats.generated_continuations,
                (unsigned long long)profile.stats.generated_tail_frame_reuses,
                (unsigned long long)profile.stats.deterministic_tail_collections,
                (unsigned long long)profile.stats.deterministic_goal_roots_scanned,
                (unsigned long long)
                    profile.stats.activation_view_goal_admissions,
                (unsigned long long)
                    profile.stats.activation_view_rule_attempts,
                (unsigned long long)
                    profile.stats.activation_view_rule_matches,
                (unsigned long long)
                    profile.stats.activation_view_fallback_materializations,
                (unsigned long long)
                    profile.stats.ground_pattern_rule_attempts,
                (unsigned long long)
                    profile.stats.ground_pattern_rule_matches,
                (unsigned long long)
                    profile.stats.positional_linear_rule_attempts,
                (unsigned long long)
                    profile.stats.positional_linear_rule_fallbacks,
                (unsigned long long)
                    profile.stats.deferred_epoch_goal_materializations,
                (unsigned long long)
                    profile.stats.epoch_goal_materializations_not_admitted,
                (unsigned long long)
                    profile.stats.epoch_goal_materializations_stale,
                (unsigned long long)
                    profile.stats
                        .epoch_goal_materializations_not_range_restricted,
                (unsigned long long)
                    profile.stats.epoch_goal_materializations_consumer_unsafe,
                (unsigned long long)
                    profile.stats.non_epoch_goal_materialization_attempts,
                (unsigned long long)
                    profile.stats.structural_shape_guard_attempts,
                (unsigned long long)
                    profile.stats.structural_shape_guard_rejections,
                (unsigned long long)
                    profile.stats.rigid_coordinate_dispatches,
                (unsigned long long)
                    profile.stats.rigid_coordinate_rejections,
                (unsigned long long)
                    profile.stats.indexed_candidate_visits,
                (unsigned long long)
                    profile.stats.full_scan_candidate_visits,
                (unsigned long long)
                    profile.stats.generated_raw_tail_deterministic_continuations,
                (unsigned long long)
                    profile.stats.generated_tail_deterministic_continuations,
                (unsigned long long)
                    profile.stats.deferred_shape_guard_attempts,
                (unsigned long long)profile.stats.deterministic_binding_collections,
                (unsigned long long)profile.stats.deterministic_binding_roots_scanned,
                (unsigned long long)profile.stats.deterministic_binding_items_discarded,
                (unsigned long long)profile.stats.deterministic_trail_entries_discarded,
                (unsigned long long)profile.stats.deterministic_arena_bytes_copied,
                (unsigned long long)profile.stats.deterministic_arena_bytes_reclaimed,
                (unsigned long long)profile.stats.goal_materialization_arena_bytes,
                (unsigned long long)profile.stats.generated_match_arena_bytes,
                (unsigned long long)profile.stats.body_expansion_arena_bytes,
                (unsigned long long)profile.stats.pending_goal_node_arena_bytes,
                (unsigned long long)profile.stats.rollback_arena_bytes_reclaimed,
                (unsigned long long)profile.stats.ground_dense_match_nodes,
                (unsigned long long)
                    profile.stats.ground_dense_expression_materializations,
                (unsigned long long)
                    profile.stats.ground_dense_rigid_subtrees_reused,
                (unsigned long long)
                    profile.stats.ground_dense_view_nodes,
                (unsigned long long)
                    profile.stats.ground_dense_view_variable_resolutions,
                (unsigned long long)
                    profile.stats.ground_dense_view_deferrals,
                (unsigned long long)
                    profile.stats.compiled_relation_dispatches,
                (unsigned long long)
                    profile.stats.compiled_relation_matches,
                (unsigned long long)
                    profile.stats.compiled_relation_deferrals,
                profile.stats.maximum_search_frame_depth,
                profile.stats.maximum_goal_depth);
        }
        ppcertificate_gslt_relational_runtime_v1_free(
            &resource->proof_generated_runtime);
    }
    if (resource->proof_machine_vm_ready)
        pposlf_native_type_vm_v1_free(&resource->proof_machine_vm);
    if (resource->proof_machine_native_types_ready)
        pposlf_native_type_plan_v1_free(
            &resource->proof_machine_native_types);
    if (resource->proof_frame_cache_admissions_ready)
        free(resource->proof_frame_cache_admissions);
    if (resource->proof_frame_decoders_ready)
        free(resource->proof_frame_decoders);
    if (resource->proof_workspace_ready)
        ppcertificate_gslt_relational_machine_v1_workspace_free(
            &resource->proof_workspace);
    if (resource->proof_storage_plan_ready)
        ppproof_storage_plan_v1_free(&resource->proof_storage_plan);
    if (resource->proof_native_types_ready)
        pposlf_native_type_plan_v1_free(&resource->proof_native_types);
    if (resource->proof_relational_ready)
        ppcertificate_gslt_relational_assertion_v1_free(
            &resource->proof_relational);
    if (resource->proof_evidence_ready)
        ppcertificate_gslt_sequence_evidence_abi_v1_free(
            &resource->proof_evidence);
    if (resource->proof_plan_ready)
        ppcertificate_gslt_plan_v1_free(&resource->proof_plan);
    if (resource->parser_guarded_exec_initialized) {
        ppguarded_lex_exec_v1_plan_free(
            &resource->parser_guarded_exec);
        ppguarded_lex_v1_plan_free(&resource->parser_guarded_plan);
        ppguard_plan_v1_free(&resource->parser_guard_plan);
        ppguard_evidence_wire_v1_free(
            &resource->parser_guard_evidence);
        pplex_v1_plan_free(&resource->parser_lexical_plan);
        rsnfa_v1_plan_free(&resource->parser_guard_nfa);
        rsnfa_v1_plan_free(&resource->parser_lexical_nfa);
        fh_answer_stream_v1_free(
            &resource->parser_guarded_answers);
        fh_answer_stream_v1_free(&resource->parser_guard_answers);
        fh_answer_stream_v1_free(
            &resource->parser_lexical_answers);
    }
    if (resource->compiled_state_ready)
        pprelational_state_program_v1_plan_free(&resource->compiled_state);
    if (resource->compiled_span_mask_ready)
        ppoccurrence_span_mask_v1_plan_free(
            &resource->compiled_span_mask);
    if (resource->compiled_fold_ready)
        ppoccurrence_fold_v1_plan_free(&resource->compiled_fold);
    if (resource->compiled_program_ready)
        ppguarded_lex_cursor_v1_program_free(&resource->compiled_program);
    if (resource->compiled_cursor_handle)
        (void)dlclose(resource->compiled_cursor_handle);
#endif
    ppabi_v1_pack_free(&resource->pack);
    ppabi_v1_wire_free(&resource->wire);
    free(resource->name);
    free(resource->manifest_path);
    free(resource->pack_path);
    free(resource->program_path);
    free(resource->import_entry);
    free(resource->source_category);
    free(resource->result_category);
#ifndef CETTA_LANGDEF_ARTIFACT_ONLY
    cetta_language_def_core_v1_free(&resource->source_language);
    cetta_op_lang_v1_free(&resource->source_language_wire);
    cetta_language_def_core_v1_free(&resource->result_language);
    cetta_op_lang_v1_free(&resource->result_language_wire);
#endif
    free(resource->compiled_cursor_path);
    free(resource->proof_machine_native_types_path);
    free(resource->proof_generated_runtime_path);
    free(resource);
}

#ifdef CETTA_LANGDEF_COMPILED_CURSOR_RUNTIME
static bool langdef_compiled_cursor_load(CettaLangDefV1 *resource,
                                         const char *path,
                                         char *error,
                                         size_t error_size) {
    CettaLangDefCompiledCursorEntryV1 entry;
    const char *descriptor_program_digest;
    const char *descriptor_fold_digest;
    const char *descriptor_span_mask_digest = NULL;
    const char *descriptor_state_digest = NULL;
    const char *descriptor_source_control_digest = NULL;
    const char *dynamic_error;

    if (!resource || !path)
        return langdef_set_error(error, error_size,
                                 "invalid compiled cursor request");
    resource->compiled_cursor_handle = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    if (!resource->compiled_cursor_handle) {
        dynamic_error = dlerror();
        return langdef_set_error(
            error, error_size, "cannot load compiled cursor: %s",
            dynamic_error ? dynamic_error : "dynamic loader failure");
    }
    (void)dlerror();
    entry = (CettaLangDefCompiledCursorEntryV1)dlsym(
        resource->compiled_cursor_handle,
        CETTA_LANGDEF_COMPILED_CURSOR_V1_SYMBOL);
    dynamic_error = dlerror();
    if (dynamic_error || !entry)
        return langdef_set_error(
            error, error_size, "compiled cursor omits its descriptor: %s",
            dynamic_error ? dynamic_error : "missing entry point");
    resource->compiled_cursor = entry();
    if (!resource->compiled_cursor ||
        resource->compiled_cursor->abi_version !=
            CETTA_LANGDEF_COMPILED_CURSOR_V1_ABI ||
        !resource->compiled_cursor->program_init ||
        !resource->compiled_cursor->program_digest ||
        !resource->compiled_cursor->occurrence_fold_init ||
        !resource->compiled_cursor->occurrence_fold_digest ||
        ((resource->compiled_cursor->occurrence_span_mask_init == NULL) !=
         (resource->compiled_cursor->occurrence_span_mask_digest == NULL)) ||
        ((resource->compiled_cursor->relational_state_init == NULL) !=
         (resource->compiled_cursor->relational_state_digest == NULL)) ||
        ((resource->compiled_cursor->source_control_init == NULL) !=
         (resource->compiled_cursor->source_control_digest == NULL)))
        return langdef_set_error(error, error_size,
                                 "compiled cursor has an invalid descriptor");

    ppguarded_lex_cursor_v1_program_init(&resource->compiled_program);
    resource->compiled_program_ready = true;
    ppoccurrence_fold_v1_plan_init(&resource->compiled_fold);
    resource->compiled_fold_ready = true;
    if (!resource->compiled_cursor->program_init(
            &resource->compiled_program, error, error_size) ||
        !resource->compiled_cursor->occurrence_fold_init(
            &resource->compiled_program, &resource->compiled_fold,
            error, error_size))
        return false;
    descriptor_program_digest =
        resource->compiled_cursor->program_digest();
    descriptor_fold_digest =
        resource->compiled_cursor->occurrence_fold_digest();
    if (!descriptor_program_digest || !descriptor_fold_digest ||
        strcmp(descriptor_program_digest,
               resource->compiled_program.program_digest) != 0 ||
        strcmp(descriptor_fold_digest,
               resource->compiled_fold.plan_digest) != 0 ||
        strcmp(resource->compiled_program.base_pack_digest,
               resource->pack.pack_digest) != 0 ||
        strcmp(resource->compiled_fold.base_pack_digest,
               resource->pack.pack_digest) != 0 ||
        !ppoccurrence_fold_v1_plan_validate_program(
            &resource->compiled_program, &resource->compiled_fold,
            error, error_size))
        return langdef_set_error(
            error, error_size,
            "compiled cursor disagrees with its parser pack or fold plan");
    if (resource->compiled_cursor->occurrence_span_mask_init) {
        ppoccurrence_span_mask_v1_plan_init(
            &resource->compiled_span_mask);
        resource->compiled_span_mask_ready = true;
        if (!resource->compiled_cursor->occurrence_span_mask_init(
                &resource->compiled_program, &resource->compiled_fold,
                &resource->compiled_span_mask, error, error_size)) {
            return false;
        }
        descriptor_span_mask_digest =
            resource->compiled_cursor->occurrence_span_mask_digest();
        if (!descriptor_span_mask_digest ||
            strcmp(descriptor_span_mask_digest,
                   resource->compiled_span_mask.plan_digest) != 0 ||
            !ppoccurrence_span_mask_v1_plan_validate(
                &resource->compiled_program, &resource->compiled_fold,
                &resource->compiled_span_mask, error, error_size)) {
            return langdef_set_error(
                error, error_size,
                "compiled occurrence span mask disagrees with its fold plan");
        }
    }
    if (resource->compiled_cursor->relational_state_init) {
        pprelational_state_program_v1_plan_init(&resource->compiled_state);
        resource->compiled_state_ready = true;
        if (!resource->compiled_cursor->relational_state_init(
                &resource->compiled_fold, &resource->compiled_state,
                error, error_size))
            return false;
        descriptor_state_digest =
            resource->compiled_cursor->relational_state_digest();
        if (!descriptor_state_digest ||
            strcmp(descriptor_state_digest,
                   resource->compiled_state.plan_digest) != 0 ||
            !pprelational_state_program_v1_plan_validate(
                &resource->compiled_fold, &resource->compiled_state,
                error, error_size))
            return langdef_set_error(
                error, error_size,
                "compiled state program disagrees with its fold plan");
    }
    if (resource->compiled_cursor->source_control_init) {
        ppsource_resolution_control_v1_plan_init(
            &resource->compiled_source_control);
        resource->compiled_source_control_ready = true;
        if (!resource->compiled_cursor->source_control_init(
                &resource->compiled_source_control, error, error_size))
            return false;
        descriptor_source_control_digest =
            resource->compiled_cursor->source_control_digest();
        if (!descriptor_source_control_digest ||
            strcmp(descriptor_source_control_digest,
                   resource->compiled_source_control.plan_digest) != 0 ||
            !ppsource_resolution_control_v1_plan_validate(
                &resource->compiled_source_control, error, error_size)) {
            return langdef_set_error(
                error, error_size,
                "compiled source control disagrees with its generated plan");
        }
    }
    return true;
}

static int32_t langdef_extension_artifact_find(
    const CettaLangDefManifestV1 *manifest, const char *role) {
    uint32_t index;
    if (!manifest || !role)
        return -1;
    for (index = 0u; index < manifest->extension_artifact_len; index++) {
        if (strcmp(manifest->extension_artifact_roles[index], role) == 0)
            return (int32_t)index;
    }
    return -1;
}

PPGuardedLexExecV1Limits langdef_guarded_parser_limits(void) {
    return (PPGuardedLexExecV1Limits){
        .dfa_state_limit = UINT32_C(65536),
        .dfa_transition_limit = UINT32_C(2000000),
        .scan_work_limit = UINT64_C(20000000),
        .scan_token_limit = UINT32_C(2000000),
        .witness_work_limit = UINT32_C(10000000),
        .parse_work_limit = UINT32_C(50000000),
        .replay_depth = LANGDEF_DEFAULT_REPLAY_DEPTH,
        .result_limit = UINT32_C(1000000),
    };
}

static bool langdef_guarded_parser_extension_load(
    CettaLangDefV1 *resource,
    const CettaLangDefManifestV1 *manifest,
    const char artifact_paths[][PATH_MAX],
    char *error, size_t error_size) {
    PPGuardPlanV1ProvenanceInput provenance;
    PPGuardedLexExecV1Limits limits;
    char regular_compiler_digest[65];
    char guarded_compiler_digest[65];
    int32_t lexical_index;
    int32_t guard_index;
    int32_t evidence_index;
    int32_t guarded_index;
    int32_t regular_compiler_index;
    int32_t guarded_compiler_index;

    lexical_index = langdef_extension_artifact_find(
        manifest, "parser-lexical-nfa-v1");
    guard_index = langdef_extension_artifact_find(
        manifest, "parser-guard-nfa-v1");
    evidence_index = langdef_extension_artifact_find(
        manifest, "parser-positive-guard-evidence-v1");
    guarded_index = langdef_extension_artifact_find(
        manifest, "parser-guarded-nfa-v1");
    regular_compiler_index = langdef_extension_artifact_find(
        manifest, "parser-regular-span-compiler-v1");
    guarded_compiler_index = langdef_extension_artifact_find(
        manifest, "parser-guarded-span-compiler-v1");

    if (lexical_index < 0 && guard_index < 0 && evidence_index < 0 &&
        guarded_index < 0 && regular_compiler_index < 0 &&
        guarded_compiler_index < 0) {
        if (!manifest->parser_pack_expected_closed)
            return langdef_set_error(
                error, error_size,
                "partial parser pack lacks a guarded execution bundle");
        return true;
    }
    if (manifest->parser_pack_expected_closed || lexical_index < 0 ||
        guard_index < 0 || evidence_index < 0 || guarded_index < 0 ||
        regular_compiler_index < 0 || guarded_compiler_index < 0) {
        return langdef_set_error(
            error, error_size,
            "langdef declares an incomplete guarded parser bundle");
    }

    fh_answer_stream_v1_init(&resource->parser_lexical_answers);
    fh_answer_stream_v1_init(&resource->parser_guard_answers);
    fh_answer_stream_v1_init(&resource->parser_guarded_answers);
    rsnfa_v1_plan_init(&resource->parser_lexical_nfa);
    rsnfa_v1_plan_init(&resource->parser_guard_nfa);
    pplex_v1_plan_init(&resource->parser_lexical_plan);
    ppguard_evidence_wire_v1_init(&resource->parser_guard_evidence);
    ppguard_plan_v1_init(&resource->parser_guard_plan);
    ppguarded_lex_v1_plan_init(&resource->parser_guarded_plan);
    ppguarded_lex_exec_v1_plan_init(&resource->parser_guarded_exec);
    resource->parser_guarded_exec_initialized = true;

    if (!cetta_langdef_sha256_file(
            artifact_paths[regular_compiler_index],
            regular_compiler_digest, error, error_size) ||
        !cetta_langdef_sha256_file(
            artifact_paths[guarded_compiler_index],
            guarded_compiler_digest, error, error_size) ||
        !fh_answer_stream_v1_read(
            &resource->parser_lexical_answers,
            artifact_paths[lexical_index],
            error, error_size) ||
        resource->parser_lexical_answers.len == 0u ||
        resource->parser_lexical_answers.len > UINT32_MAX ||
        !rsnfa_v1_plan_load(
            &resource->pack, resource->parser_lexical_answers.terms,
            resource->parser_lexical_answers.len,
            &resource->parser_lexical_nfa, error, error_size) ||
        !pplex_v1_plan_build(
            &resource->pack, resource->parser_lexical_nfa.tags,
            resource->parser_lexical_nfa.nfa.tag_len,
            regular_compiler_digest,
            resource->parser_lexical_answers.digest,
            &resource->parser_lexical_plan,
            error, error_size) ||
        !fh_answer_stream_v1_read(
            &resource->parser_guard_answers,
            artifact_paths[guard_index],
            error, error_size) ||
        resource->parser_guard_answers.len == 0u ||
        resource->parser_guard_answers.len > UINT32_MAX ||
        !rsnfa_v1_plan_load(
            &resource->pack, resource->parser_guard_answers.terms,
            resource->parser_guard_answers.len,
            &resource->parser_guard_nfa, error, error_size) ||
        !ppguard_evidence_wire_v1_read(
            &resource->parser_guard_evidence,
            artifact_paths[evidence_index],
            error, error_size) ||
        !fh_answer_stream_v1_read(
            &resource->parser_guarded_answers,
            artifact_paths[guarded_index],
            error, error_size)) {
        return false;
    }
    provenance = (PPGuardPlanV1ProvenanceInput){
        .source_digest = resource->parser_guard_evidence.source_digest,
        .pre_reflection_digest =
            resource->parser_guard_evidence.pre_reflection_digest,
        .environment_digest =
            resource->parser_guard_evidence.environment_digest,
        .answer_set_digest =
            resource->parser_guard_evidence.answer_set_digest,
        .regular_compiler_digest = regular_compiler_digest,
        .guard_nfa_answer_digest =
            resource->parser_guard_answers.digest,
        .guard_nfa_tags = resource->parser_guard_nfa.tags,
        .guard_nfa_tag_len = resource->parser_guard_nfa.nfa.tag_len,
        .derivations = resource->parser_guard_evidence.derivations,
        .derivation_len =
            resource->parser_guard_evidence.derivation_len,
    };
    limits = langdef_guarded_parser_limits();
    if (!ppguard_plan_v1_build(
            &resource->pack, &resource->parser_lexical_plan,
            &provenance, &resource->parser_guard_plan,
            error, error_size) ||
        !ppguarded_lex_v1_plan_build(
            &resource->pack, &resource->parser_lexical_plan,
            &resource->parser_guard_plan,
            resource->parser_guarded_answers.terms,
            resource->parser_guarded_answers.len,
            guarded_compiler_digest,
            resource->parser_guarded_answers.digest,
            &resource->parser_guarded_plan,
            error, error_size) ||
        !ppguarded_lex_exec_v1_plan_build(
            &resource->pack, resource->wire.start,
            &resource->parser_lexical_plan,
            &resource->parser_guard_plan,
            &resource->parser_guarded_plan,
            &resource->parser_lexical_nfa,
            &resource->parser_guard_nfa, &limits,
            &resource->parser_guarded_exec,
            error, error_size)) {
        return false;
    }
    resource->parser_guarded_exec_ready = true;
    return true;
}

static bool langdef_proof_extension_load(
    CettaLangDefV1 *resource,
    const CettaLangDefManifestV1 *manifest,
    const char artifact_paths[][PATH_MAX],
    char *error, size_t error_size) {
    PPCertificateGSLTArticleV1Limits limits;
    int32_t plan_index;
    int32_t evidence_index;
    int32_t relational_index;
    int32_t native_types_index;
    int32_t machine_native_types_index;
    int32_t generated_runtime_index;
    int32_t storage_plan_index;
    uint32_t proof_machine_index;
    uint32_t exact_action_machine_matches = 0u;

    if (!resource || !manifest)
        return langdef_set_error(error, error_size,
                                 "invalid langdef extension request");
    if (manifest->extension_artifact_len == 0u) {
        if (manifest->extension_source_len != 0u)
            return langdef_set_error(
                error, error_size,
                "langdef has extension sources but no executable artifacts");
        return true;
    }
    plan_index = langdef_extension_artifact_find(
        manifest, "proof-plan-v1");
    evidence_index = langdef_extension_artifact_find(
        manifest, "proof-evidence-v1");
    relational_index = langdef_extension_artifact_find(
        manifest, "proof-relational-v1");
    native_types_index = langdef_extension_artifact_find(
        manifest, "proof-semantic-ntt-v1");
    machine_native_types_index = langdef_extension_artifact_find(
        manifest, "proof-machine-ntt-v1");
    generated_runtime_index = langdef_extension_artifact_find(
        manifest, "proof-relational-runtime-v1");
    storage_plan_index = langdef_extension_artifact_find(
        manifest, "proof-storage-plan-v1");
    if (plan_index < 0 && evidence_index < 0 && relational_index < 0 &&
        native_types_index < 0 && machine_native_types_index < 0 &&
        generated_runtime_index < 0 && storage_plan_index < 0)
        return true;
    if (manifest->extension_source_len == 0u || plan_index < 0 ||
        evidence_index < 0 || relational_index < 0)
        return langdef_set_error(
            error, error_size,
            "langdef declares an unsupported or incomplete extension bundle");
    if ((native_types_index < 0) != (storage_plan_index < 0))
        return langdef_set_error(
            error, error_size,
            "langdef declares an incomplete native frame bundle");
    if ((machine_native_types_index < 0) != (generated_runtime_index < 0))
        return langdef_set_error(
            error, error_size,
            "langdef declares an incomplete generated proof runtime bundle");
    if (!resource->compiled_state_ready)
        return langdef_set_error(
            error, error_size,
            "proof extension requires a compiled relational state program");

    limits = ppcertificate_gslt_article_v1_default_limits();
    ppcertificate_gslt_plan_v1_init(&resource->proof_plan);
    resource->proof_plan_ready = true;
    if (ppcertificate_gslt_plan_v1_load(
            &resource->proof_plan, artifact_paths[plan_index], &limits,
            error, error_size) != PPCERTIFICATE_GSLT_ARTICLE_V1_OK)
        return false;
    ppcertificate_gslt_sequence_evidence_abi_v1_init(
        &resource->proof_evidence);
    resource->proof_evidence_ready = true;
    if (ppcertificate_gslt_sequence_evidence_abi_v1_load(
            &resource->proof_evidence, artifact_paths[evidence_index],
            &resource->proof_plan, error, error_size) !=
        PPCERTIFICATE_GSLT_ARTICLE_V1_OK)
        return false;
    ppcertificate_gslt_relational_assertion_v1_init(
        &resource->proof_relational);
    resource->proof_relational_ready = true;
    if (ppcertificate_gslt_relational_assertion_v1_load(
            &resource->proof_relational,
            artifact_paths[relational_index], &resource->proof_plan,
            &resource->compiled_state, error, error_size) !=
        PPCERTIFICATE_GSLT_ARTICLE_V1_OK)
        return false;
    if (native_types_index >= 0) {
        pposlf_native_type_plan_v1_init(&resource->proof_native_types);
        resource->proof_native_types_ready = true;
        if (!pposlf_native_type_plan_v1_load(
                &resource->proof_native_types,
                artifact_paths[native_types_index], error, error_size))
            return false;
        ppproof_storage_plan_v1_init(&resource->proof_storage_plan);
        resource->proof_storage_plan_ready = true;
        if (!ppproof_storage_plan_v1_load(
                &resource->proof_storage_plan,
                artifact_paths[storage_plan_index], error, error_size))
            return false;
        if (resource->proof_storage_plan.machine_len !=
            resource->compiled_state.proof_machine_len)
            return langdef_set_error(
                error, error_size,
                "native frame plan and compiled state name different machines");
        for (proof_machine_index = 0u;
             proof_machine_index <
                 resource->compiled_state.proof_machine_len;
             proof_machine_index++) {
            const PPProofPreparedActionCaseV1 *action_cases = NULL;
            uint32_t action_case_len = 0u;
            if (!ppproof_storage_plan_v1_exact_action_selector(
                    &resource->proof_storage_plan,
                    &resource->compiled_state, proof_machine_index,
                    &action_cases, &action_case_len,
                    error, error_size))
                return false;
            if (resource->proof_relational.execution.machine &&
                resource->compiled_state.proof_machines[
                    proof_machine_index].name &&
                strcmp(resource->proof_relational.execution.machine,
                       resource->compiled_state.proof_machines[
                           proof_machine_index].name) == 0) {
                if (exact_action_machine_matches != 0u)
                    return langdef_set_error(
                        error, error_size,
                        "proof runtime names more than one exact action selector");
                resource->proof_exact_action_cases = action_cases;
                resource->proof_exact_action_case_len = action_case_len;
                exact_action_machine_matches++;
            }
        }
        if (exact_action_machine_matches != 1u ||
            !resource->proof_exact_action_cases ||
            resource->proof_exact_action_case_len == 0u)
            return langdef_set_error(
                error, error_size,
                "proof runtime lacks its admitted exact action selector");
    }
    if (machine_native_types_index >= 0) {
        resource->proof_machine_native_types_path = langdef_text_dup(
            artifact_paths[machine_native_types_index]);
        resource->proof_generated_runtime_path = langdef_text_dup(
            artifact_paths[generated_runtime_index]);
        if (!resource->proof_machine_native_types_path ||
            !resource->proof_generated_runtime_path)
            return langdef_set_error(
                error, error_size,
                "cannot retain generated proof runtime artifact paths");
    }
    if (!ppcertificate_gslt_relational_machine_v1_workspace_init(
            &resource->proof_workspace))
        return langdef_set_error(
            error, error_size,
            "cannot initialize proof-call workspace");
    if (resource->proof_storage_plan_ready &&
        resource->proof_storage_plan.repetition_cache_len != 0u &&
        !ppcertificate_gslt_relational_machine_v1_workspace_set_repetition_policy(
            &resource->proof_workspace,
            CETTA_GSLT_REPETITION_POLICY_SECOND_OCCURRENCE_V1)) {
        ppcertificate_gslt_relational_machine_v1_workspace_free(
            &resource->proof_workspace);
        return langdef_set_error(
            error, error_size,
            "cannot apply generated proof repetition-cache policy");
    }
    resource->proof_workspace_ready = true;
    resource->proof_extension_ready = true;
    return true;
}

bool langdef_generated_proof_prepare(
    CettaLangDefV1 *resource, char *error, size_t error_size) {
    const PPOSLFNativeVMLimitsV1 vm_limits = {
        .maximum_rule_attempts = LANGDEF_DEFAULT_PROOF_RULE_ATTEMPTS,
        .maximum_goal_depth = LANGDEF_GENERATED_PROOF_GOAL_DEPTH,
    };
    bool native_types_init = false;
    bool vm_init = false;
    bool runtime_init = false;

    if (!resource || !resource->compiled_state_ready ||
        !resource->proof_machine_native_types_path ||
        !resource->proof_generated_runtime_path)
        return langdef_set_error(
            error, error_size,
            "generated relational proof backend lacks a sealed program");
    if (resource->proof_machine_native_types_ready ||
        resource->proof_machine_vm_ready ||
        resource->proof_generated_runtime_ready) {
        if (!resource->proof_machine_native_types_ready ||
            !resource->proof_machine_vm_ready ||
            !resource->proof_generated_runtime_ready)
            return langdef_set_error(
                error, error_size,
                "generated relational proof backend is partially prepared");
        return true;
    }

    /* Prepare directly inside resource because both the VM and the
     * generated relational runtime retain borrowed pointers to the
     * native type plan and VM structs across calls. */
    pposlf_native_type_plan_v1_init(&resource->proof_machine_native_types);
    native_types_init = true;
    if (!pposlf_native_type_plan_v1_load(
            &resource->proof_machine_native_types,
            resource->proof_machine_native_types_path,
            error, error_size))
        goto fail;
    pposlf_native_type_vm_v1_init(&resource->proof_machine_vm);
    vm_init = true;
    if (!pposlf_native_type_vm_v1_prepare(
            &resource->proof_machine_vm,
            &resource->proof_machine_native_types,
            error, error_size))
        goto fail;
    ppcertificate_gslt_relational_runtime_v1_init(
        &resource->proof_generated_runtime);
    runtime_init = true;
    if (!ppcertificate_gslt_relational_runtime_v1_prepare(
            &resource->proof_generated_runtime,
            resource->proof_generated_runtime_path,
            &resource->compiled_state,
            &resource->proof_machine_native_types,
            &resource->proof_machine_vm,
            vm_limits,
            error, error_size))
        goto fail;

    resource->proof_machine_native_types_ready = true;
    resource->proof_machine_vm_ready = true;
    resource->proof_generated_runtime_ready = true;
    return true;

fail:
    if (runtime_init)
        ppcertificate_gslt_relational_runtime_v1_free(
            &resource->proof_generated_runtime);
    if (vm_init)
        pposlf_native_type_vm_v1_free(&resource->proof_machine_vm);
    if (native_types_init)
        pposlf_native_type_plan_v1_free(
            &resource->proof_machine_native_types);
    return false;
}

bool langdef_proof_frame_prepare(
    CettaLangDefV1 *resource, char *error, size_t error_size) {
    PPFirstOrderFrameDecoderV1 *decoders = NULL;
    PPRelationalStackProofV1CacheAdmission *admissions = NULL;
    uint32_t machine_len;
    uint32_t machine_index;
    bool ok = false;

    if (!resource || !resource->compiled_state_ready ||
        !resource->proof_native_types_ready ||
        !resource->proof_storage_plan_ready)
        return langdef_set_error(
            error, error_size,
            "direct frame machine lacks generated analysis");
    machine_len = resource->compiled_state.proof_machine_len;
    if (resource->proof_frame_decoders_ready ||
        resource->proof_frame_cache_admissions_ready) {
        if (!resource->proof_frame_decoders_ready ||
            !resource->proof_frame_cache_admissions_ready ||
            resource->proof_frame_decoder_len != machine_len)
            return langdef_set_error(
                error, error_size,
                "direct frame machine has inconsistent admission");
        return true;
    }
    decoders = calloc(
        machine_len ? machine_len : 1u, sizeof(*decoders));
    admissions = calloc(
        machine_len ? machine_len : 1u, sizeof(*admissions));
    if (!decoders || !admissions) {
        langdef_set_error(
            error, error_size,
            "cannot allocate direct frame-machine admission");
        goto done;
    }
    for (machine_index = 0u; machine_index < machine_len; machine_index++) {
        if (!ppfirst_order_frame_decoder_v1_admit(
                &resource->proof_storage_plan,
                &resource->proof_native_types,
                &resource->compiled_state, machine_index,
                &decoders[machine_index], error, error_size) ||
            !ppfirst_order_frame_decoder_v1_validate_state_program(
                &decoders[machine_index], &resource->compiled_state,
                machine_index, error, error_size) ||
            !ppfirst_order_frame_decoder_v1_cache_admission(
                &decoders[machine_index], &resource->compiled_state,
                machine_index, &admissions[machine_index],
                error, error_size))
            goto done;
    }
    resource->proof_frame_decoders = decoders;
    resource->proof_frame_cache_admissions = admissions;
    resource->proof_frame_decoder_len = machine_len;
    resource->proof_frame_decoders_ready = true;
    resource->proof_frame_cache_admissions_ready = true;
    decoders = NULL;
    admissions = NULL;
    ok = true;

done:
    free(admissions);
    free(decoders);
    return ok;
}

#endif
#ifndef CETTA_LANGDEF_ARTIFACT_ONLY
static int32_t langdef_result_language_artifact_index(
    const CettaLangDefManifestV1 *manifest) {
    uint32_t index;

    if (!manifest)
        return -1;
    for (index = 0u; index < manifest->extension_artifact_len; index++) {
        if (strcmp(manifest->extension_artifact_roles[index],
                   "result-language-def-v1") == 0) {
            return (int32_t)index;
        }
    }
    return -1;
}

static int32_t langdef_source_language_artifact_index(
    const CettaLangDefManifestV1 *manifest) {
    uint32_t index;

    if (!manifest)
        return -1;
    for (index = 0u; index < manifest->extension_artifact_len; index++) {
        if (strcmp(manifest->extension_artifact_roles[index],
                   "source-language-def-v1") == 0) {
            return (int32_t)index;
        }
    }
    return -1;
}

static bool langdef_core_has_unique_type(
    const CettaLanguageDefCoreV1 *language,
    const char *name) {
    size_t name_len;
    uint32_t matches = 0u;
    uint32_t index;

    if (!language || !name)
        return false;
    name_len = strlen(name);
    if (name_len == 0u || name_len > UINT32_MAX)
        return false;
    for (index = 0u; index < language->type_len; index++) {
        const CettaLdTextV1 *candidate = &language->types[index].name;
        if (candidate->len == (uint32_t)name_len &&
            candidate->bytes &&
            memcmp(candidate->bytes, name, name_len) == 0) {
            matches++;
        }
    }
    return matches == 1u;
}

static bool langdef_result_language_load(
    CettaLangDefV1 *resource,
    const CettaLangDefManifestV1 *manifest,
    char paths[][PATH_MAX],
    char *error,
    size_t error_size) {
    CettaOpLangV1Status wire_status = CETTA_OP_LANG_V1_INTERNAL_FAILURE;
    CettaLdCoreV1Status core_status = CETTA_LD_CORE_V1_BAD_ARGUMENT;
    int32_t artifact_index;

    if (!resource || !manifest)
        return langdef_set_error(
            error, error_size,
            "invalid result-language load arguments");
    artifact_index = langdef_result_language_artifact_index(manifest);
    if (artifact_index < 0)
        return manifest->result_category == NULL;
    if (!manifest->result_category)
        return langdef_set_error(
            error, error_size,
            "result language has no declared result category");
    if (!cetta_op_lang_v1_parse_file(
            &resource->result_language_wire,
            paths[(uint32_t)artifact_index],
            4000000u, 8000000u, &wire_status,
            error, error_size) ||
        !cetta_language_def_core_v1_decode(
            &resource->result_language,
            &resource->result_language_wire,
            200000u, &core_status, error, error_size)) {
        return false;
    }
    if (!langdef_core_has_unique_type(
            &resource->result_language, manifest->result_category)) {
        return langdef_set_error(
            error, error_size,
            "result category is not uniquely declared by the result LanguageDef");
    }
    resource->result_language_ready = true;
    return true;
}

static bool langdef_source_language_load(
    CettaLangDefV1 *resource,
    const CettaLangDefManifestV1 *manifest,
    char paths[][PATH_MAX],
    char *error,
    size_t error_size) {
    CettaOpLangV1Status wire_status = CETTA_OP_LANG_V1_INTERNAL_FAILURE;
    CettaLdCoreV1Status core_status = CETTA_LD_CORE_V1_BAD_ARGUMENT;
    int32_t artifact_index;

    if (!resource || !manifest)
        return langdef_set_error(
            error, error_size,
            "invalid source-language load arguments");
    artifact_index = langdef_source_language_artifact_index(manifest);
    if (artifact_index < 0)
        return manifest->source_category == NULL;
    if (!manifest->source_category)
        return langdef_set_error(
            error, error_size,
            "source language has no declared source category");
    if (!cetta_op_lang_v1_parse_file(
            &resource->source_language_wire,
            paths[(uint32_t)artifact_index],
            4000000u, 8000000u, &wire_status,
            error, error_size) ||
        !cetta_language_def_core_v1_decode(
            &resource->source_language,
            &resource->source_language_wire,
            200000u, &core_status, error, error_size)) {
        return false;
    }
    if (!langdef_core_has_unique_type(
            &resource->source_language, manifest->source_category)) {
        return langdef_set_error(
            error, error_size,
            "source category is not uniquely declared by the source LanguageDef");
    }
    resource->source_language_ready = true;
    return true;
}

#endif
CettaLangDefV1 *langdef_load_resource(const char *manifest_argument,
                                             char *error,
                                             size_t error_size) {
    char *manifest_path = NULL;
    char pack_path[PATH_MAX];
    char lock_path[PATH_MAX];
    char program_source_path[PATH_MAX];
    char program_path[PATH_MAX];
    char compiled_cursor_path[PATH_MAX];
    char extension_artifact_paths[
        CETTA_LANGDEF_MAX_EXTENSION_ARTIFACTS][PATH_MAX];
    Arena manifest_arena;
    Arena lock_arena;
    Atom *manifest_root = NULL;
    Atom *lock_root = NULL;
    CettaLangDefManifestV1 manifest;
    CettaLangDefLockV1 lock;
    CettaLangDefV1 *resource = NULL;
    char manifest_sha256[65];
    char pack_file_sha256[65];
    char source_path[PATH_MAX];
    char source_sha256[65];
    char program_source_sha256[65];
    char program_sha256[65];
    char compiled_cursor_source_sha256[65];
    char extension_artifact_sha256[65];
    uint32_t source_index;
    bool manifest_arena_ready = false;
    bool lock_arena_ready = false;

    manifest_path = realpath(manifest_argument, NULL);
    if (!manifest_path) {
        langdef_set_error(error, error_size, "cannot resolve %s: %s",
                          manifest_argument, strerror(errno));
        goto fail;
    }
    arena_init(&manifest_arena);
    manifest_arena_ready = true;
    arena_init(&lock_arena);
    lock_arena_ready = true;
    manifest_root = cetta_langdef_read_single_form(
        manifest_path, &manifest_arena, error, error_size);
    if (!manifest_root ||
        !cetta_langdef_manifest_parse(manifest_root, &manifest,
                                      error, error_size) ||
        !cetta_langdef_path_join(manifest_path, manifest.pack_relative,
                                 pack_path, sizeof(pack_path),
                                 error, error_size) ||
        !cetta_langdef_path_join(manifest_path, manifest.lock_relative,
                                 lock_path, sizeof(lock_path),
                                 error, error_size)) {
        goto fail;
    }
    lock_root = cetta_langdef_read_single_form(
        lock_path, &lock_arena, error, error_size);
    if (!lock_root ||
        !cetta_langdef_lock_parse(lock_root, &lock, error, error_size) ||
        !cetta_langdef_sha256_file(manifest_path, manifest_sha256,
                                   error, error_size) ||
        !cetta_langdef_sha256_file(pack_path, pack_file_sha256,
                                   error, error_size)) {
        goto fail;
    }
    if (strcmp(lock.manifest_sha256, manifest_sha256) != 0 ||
        strcmp(lock.pack_file_sha256, pack_file_sha256) != 0) {
        langdef_set_error(error, error_size,
                          "langdef artifact hash does not match its lock");
        goto fail;
    }
    if (manifest.source_len != lock.source_len) {
        langdef_set_error(error, error_size,
                          "langdef source list disagrees with its lock");
        goto fail;
    }
    if (manifest.extension_source_len != lock.extension_source_len ||
        manifest.extension_artifact_len != lock.extension_artifact_len) {
        langdef_set_error(
            error, error_size,
            "langdef extension composition disagrees with its lock");
        goto fail;
    }
    if ((manifest.program_relative == NULL) !=
        (lock.program_sha256 == NULL)) {
        langdef_set_error(error, error_size,
                          "langdef program list disagrees with its lock");
        goto fail;
    }
    if ((manifest.compiled_cursor_relative == NULL) !=
        (lock.compiled_cursor_source_sha256 == NULL)) {
        langdef_set_error(
            error, error_size,
            "langdef compiled cursor disagrees with its lock");
        goto fail;
    }
    for (source_index = 0u; source_index < manifest.source_len; source_index++) {
        if (strcmp(manifest.sources[source_index],
                   lock.source_paths[source_index]) != 0 ||
            !cetta_langdef_path_join(manifest_path,
                                     manifest.sources[source_index],
                                     source_path, sizeof(source_path),
                                     error, error_size) ||
            !cetta_langdef_sha256_file(source_path, source_sha256,
                                       error, error_size) ||
            strcmp(source_sha256, lock.source_sha256s[source_index]) != 0) {
            if (!error[0])
                langdef_set_error(error, error_size,
                                  "langdef source hash does not match its lock");
            goto fail;
        }
    }
    for (source_index = 0u;
         source_index < manifest.extension_source_len; source_index++) {
        if (strcmp(manifest.extension_sources[source_index],
                   lock.extension_source_paths[source_index]) != 0 ||
            !cetta_langdef_path_join(
                manifest_path, manifest.extension_sources[source_index],
                source_path, sizeof(source_path), error, error_size) ||
            !cetta_langdef_sha256_file(
                source_path, source_sha256, error, error_size) ||
            strcmp(source_sha256,
                   lock.extension_source_sha256s[source_index]) != 0) {
            if (!error[0])
                langdef_set_error(
                    error, error_size,
                    "langdef extension-source hash does not match its lock");
            goto fail;
        }
    }
    for (source_index = 0u;
         source_index < manifest.extension_artifact_len; source_index++) {
        if (strcmp(manifest.extension_artifact_roles[source_index],
                   lock.extension_artifact_roles[source_index]) != 0 ||
            strcmp(manifest.extension_artifact_relatives[source_index],
                   lock.extension_artifact_paths[source_index]) != 0 ||
            !cetta_langdef_path_join(
                manifest_path,
                manifest.extension_artifact_relatives[source_index],
                extension_artifact_paths[source_index],
                sizeof(extension_artifact_paths[source_index]),
                error, error_size) ||
            !cetta_langdef_sha256_file(
                extension_artifact_paths[source_index],
                extension_artifact_sha256, error, error_size) ||
            strcmp(extension_artifact_sha256,
                   lock.extension_artifact_sha256s[source_index]) != 0) {
            if (!error[0])
                langdef_set_error(
                    error, error_size,
                    "langdef extension artifact does not match its lock");
            goto fail;
        }
    }
    if (manifest.program_relative != NULL &&
        (strcmp(manifest.program_source_relative,
                lock.program_source_path) != 0 ||
         !cetta_langdef_path_join(manifest_path,
                                  manifest.program_source_relative,
                                  program_source_path,
                                  sizeof(program_source_path),
                                  error, error_size) ||
         !cetta_langdef_path_join(manifest_path,
                                  manifest.program_relative,
                                  program_path, sizeof(program_path),
                                  error, error_size) ||
         !cetta_langdef_sha256_file(program_source_path,
                                    program_source_sha256,
                                    error, error_size) ||
         !cetta_langdef_sha256_file(program_path, program_sha256,
                                    error, error_size) ||
         strcmp(program_source_sha256,
                lock.program_source_sha256) != 0 ||
         strcmp(program_sha256, lock.program_sha256) != 0)) {
        if (!error[0])
            langdef_set_error(
                error, error_size,
                "langdef program hash does not match its lock");
        goto fail;
    }
    /* The compiled cursor is sealed by the digest of the generated C it
     * was compiled from, which it carries: its own bytes depend on the
     * compiler that built it. */
    if (manifest.compiled_cursor_relative != NULL &&
        (!cetta_langdef_path_join(
             manifest_path, manifest.compiled_cursor_relative,
             compiled_cursor_path, sizeof(compiled_cursor_path),
             error, error_size) ||
         !cetta_langdef_compiled_cursor_source_sha256(
             compiled_cursor_path, compiled_cursor_source_sha256,
             error, error_size) ||
         strcmp(compiled_cursor_source_sha256,
                lock.compiled_cursor_source_sha256) != 0)) {
        if (!error[0])
            langdef_set_error(
                error, error_size,
                "compiled cursor source does not match its lock");
        goto fail;
    }

    resource = calloc(1u, sizeof(*resource));
    if (!resource) {
        langdef_set_error(error, error_size, "out of memory loading langdef");
        goto fail;
    }
    ppabi_v1_wire_init(&resource->wire);
    ppabi_v1_pack_init(&resource->pack);
#ifndef CETTA_LANGDEF_ARTIFACT_ONLY
    cetta_op_lang_v1_init(&resource->source_language_wire);
    cetta_language_def_core_v1_init(&resource->source_language);
    cetta_op_lang_v1_init(&resource->result_language_wire);
    cetta_language_def_core_v1_init(&resource->result_language);
#endif
    if (!ppabi_v1_wire_read(&resource->wire, pack_path,
                            error, error_size) ||
        !ppabi_v1_wire_load_pack(&resource->wire, &resource->pack,
                                 error, error_size)) {
        goto fail;
    }
    if (!atom_eq(resource->wire.start, manifest.start) ||
        resource->wire.expected_closed !=
            manifest.parser_pack_expected_closed ||
        strcmp(resource->pack.source_digest, lock.source_digest) != 0 ||
        strcmp(resource->pack.compiler_digest, lock.compiler_digest) != 0 ||
        strcmp(resource->pack.environment_digest,
               lock.environment_digest) != 0 ||
        strcmp(resource->pack.pack_digest, lock.pack_digest) != 0) {
        langdef_set_error(error, error_size,
                          "langdef lock disagrees with the compiled parser pack");
        goto fail;
    }
#ifndef CETTA_LANGDEF_ARTIFACT_ONLY
    if (!langdef_source_language_load(
            resource, &manifest, extension_artifact_paths,
            error, error_size)) {
        goto fail;
    }
    if (!langdef_result_language_load(
            resource, &manifest, extension_artifact_paths,
            error, error_size)) {
        goto fail;
    }
#endif
#ifdef CETTA_LANGDEF_COMPILED_CURSOR_RUNTIME
    if (!langdef_guarded_parser_extension_load(
            resource, &manifest, extension_artifact_paths,
            error, error_size))
        goto fail;
    if (manifest.compiled_cursor_relative != NULL &&
        !langdef_compiled_cursor_load(
            resource, compiled_cursor_path, error, error_size))
        goto fail;
    if (!langdef_proof_extension_load(
            resource, &manifest, extension_artifact_paths,
            error, error_size))
        goto fail;
#endif
    resource->name = langdef_text_dup(manifest.name);
    resource->manifest_path = langdef_text_dup(manifest_path);
    resource->pack_path = langdef_text_dup(pack_path);
    resource->program_path = manifest.program_relative
        ? langdef_text_dup(program_path) : NULL;
    resource->import_entry = langdef_text_dup(manifest.import_entry);
    resource->source_category = langdef_text_dup(manifest.source_category);
    resource->result_category = langdef_text_dup(manifest.result_category);
    resource->compiled_cursor_path = manifest.compiled_cursor_relative
        ? langdef_text_dup(compiled_cursor_path) : NULL;
    if (!resource->name || !resource->manifest_path || !resource->pack_path ||
        (manifest.program_relative && !resource->program_path) ||
        (manifest.import_entry && !resource->import_entry) ||
        (manifest.source_category && !resource->source_category) ||
        (manifest.result_category && !resource->result_category) ||
        (manifest.compiled_cursor_relative &&
         !resource->compiled_cursor_path)) {
        langdef_set_error(error, error_size, "out of memory loading langdef");
        goto fail;
    }
    strcpy(resource->manifest_sha256, manifest_sha256);
    strcpy(resource->pack_file_sha256, pack_file_sha256);
    free(manifest_path);
    arena_free(&lock_arena);
    arena_free(&manifest_arena);
    return resource;

fail:
    langdef_resource_free(resource);
    if (lock_arena_ready)
        arena_free(&lock_arena);
    if (manifest_arena_ready)
        arena_free(&manifest_arena);
    free(manifest_path);
    return NULL;
}

bool cetta_langdef_validate_manifest_v1(const char *manifest_path,
                                        char *error, size_t error_size) {
    CettaLangDefV1 *resource = langdef_load_resource(
        manifest_path, error, error_size);
    if (!resource)
        return false;
    langdef_resource_free(resource);
    return true;
}

#ifndef CETTA_LANGDEF_ARTIFACT_ONLY
bool langdef_registry_name_valid(const char *name) {
    const unsigned char *cursor = (const unsigned char *)name;
    if (!cursor || !*cursor)
        return false;
    while (*cursor) {
        if (!isalnum(*cursor) && *cursor != '-' && *cursor != '_')
            return false;
        cursor++;
    }
    return true;
}

Atom *langdef_admit_transform_source(CettaLangDefV1 *resource,
                                            Arena *arena,
                                            GsltCoreRefusal *refusal,
                                            Atom *transform_source) {
    CettaLdGroundTermV1Status admission_status =
        CETTA_LD_GROUND_TERM_V1_BAD_ARGUMENT;
    char admission_error[256] = {0};

    if (!resource || !arena || !refusal)
        return NULL;
    if (!resource->source_language_ready)
        return transform_source == NULL
            ? atom_bool(arena, true)
            : gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_REQUEST,
                  "generated import protocol supplied an undeclared source term");
    if (!transform_source ||
        !cetta_language_def_ground_term_v1_admit(
            &resource->source_language,
            resource->source_category,
            transform_source, UINT32_MAX,
            UINT64_C(100000000), &admission_status,
            admission_error, sizeof(admission_error))) {
        char message[512];
        (void)snprintf(
            message, sizeof(message),
            "generated transform source does not inhabit its supplied LanguageDef (%s): %s",
            cetta_ld_ground_term_v1_status_name(admission_status),
            admission_error[0] ? admission_error :
                "ground-term admission rejected the transform source");
        return gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_REQUEST, message);
    }
    return atom_bool(arena, true);
}

#endif
