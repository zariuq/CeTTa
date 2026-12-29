# Project the actual plan for both the notation and behaviour checks.
# Keep the observations so a failure gives the schedule and step proofs.
OSLF_CALLERS = runtime/oslf-callers
oslf_callers_start = (bag $(foreach who,$(2),(At $(who) Start)) (Cell Pending) Permit $(1))
oslf_callers_end = (is (bag $(foreach who,$(2),(At $(who) $(3))) (Cell $(4)) Taken $(1)))
oslf_callers_done = (split bag (single bag (built Effect top)) \
	(or $(call oslf_callers_end,$(1),$(2),Return_answered,Result) \
	    $(call oslf_callers_end,$(1),$(2),Return_raised,Failure)))
oslf_callers_agree = (nu X (and (or (dia top) $(call oslf_callers_done,$(1),$(2))) (box X)))
oslf_callers_finish = (mu X (or (and (box bot) $(call oslf_callers_done,$(1),$(2))) (and (dia top) (box X))))

define oslf_check_callers
	@runtime/oslf '$(OSLF_CALLERS)/Callers.module$(if $(4),#$(4))' '$(call oslf_callers_$(3),$(1),$(2))' \
		'$(call oslf_callers_start,$(1),$(2))' 26 work=500000 expect=$(5) \
		> $(OSLF_CALLERS)/$(1)$(if $(4),-$(4))-$(words $(2))-$(3).json
	@echo 'CallOnce $(strip $(1) $(4)), $(words $(2)) callers, $(3) $(5)'
endef

$(OSLF_CALLERS)/Once.module: runtime/oslf $(CESTA) cesta/protocols/CallOnce.module
	@mkdir -p $(OSLF_CALLERS)
	@$(CESTA) protocol plan cesta/protocols/CallOnce.module Protocols -o $(OSLF_CALLERS)/once.plan
	@runtime/oslf --protocol $(OSLF_CALLERS)/once.plan > $@.new && mv $@.new $@

.PHONY: check-oslf-callers
check-oslf-callers: $(OSLF_CALLERS)/Once.module examples/oslf/Callers.module
	@cp examples/oslf/Callers.module $(OSLF_CALLERS)/Callers.module
	$(call oslf_check_callers,Blind,Ann Bob,agree,,refuted)
	$(call oslf_check_callers,Blind,Ann Bob,agree,MayPoll,refuted)
	$(call oslf_check_callers,Recheck,Ann Bob,agree,,established)
	$(call oslf_check_callers,Recheck,Ann Bob,finish,,established)
	$(call oslf_check_callers,Recheck,Ann Bob Cid,finish,,established)
	$(call oslf_check_callers,Recheck,Ann Bob,agree,MayPoll,established)
	$(call oslf_check_callers,Recheck,Ann Bob,finish,MayPoll,refuted)

OSLF_CALLER_OBSERVATIONS = \
	--relay-fs blind $(OSLF_CALLERS)/Blind-2-agree.json \
	--relay-fs blindPoll $(OSLF_CALLERS)/Blind-MayPoll-2-agree.json \
	--relay-fs checked $(OSLF_CALLERS)/Recheck-2-agree.json \
	--relay-fs checkedPoll $(OSLF_CALLERS)/Recheck-MayPoll-2-agree.json \
	--relay-fs live $(OSLF_CALLERS)/Recheck-2-finish.json
OSLF_POLL_OBSERVATION = --relay-fs livePoll $(OSLF_CALLERS)/Recheck-MayPoll-2-finish.json

.PHONY: check-oslf-policy
check-oslf-policy: check-oslf-callers $(BIN) examples/oslf/learn.metta examples/oslf/graph.metta
	@$(BIN) --quiet --lang relay $(OSLF_CALLER_OBSERVATIONS) $(OSLF_POLL_OBSERVATION) \
		--relay-fs held $(OSLF_CALLERS)/Recheck-3-finish.json examples/oslf/learn.metta \
		> $(OSLF_CALLERS)/selected
	@cat $(OSLF_CALLERS)/selected
	@grep -Fxq '[(Pairs 16 CheckedCandidates 4)]' $(OSLF_CALLERS)/selected
	@grep -Fxq '[(Learned (Selected (Ref pendingOnly) (Ref register) 12))]' $(OSLF_CALLERS)/selected
	@grep -Fxq '[(ThreeCallers (Progress 20))]' $(OSLF_CALLERS)/selected
	@$(BIN) --quiet --lang relay $(OSLF_CALLER_OBSERVATIONS) examples/oslf/learn.metta \
		> $(OSLF_CALLERS)/withheld
	@grep -Fxq '[(Learned Withheld)]' $(OSLF_CALLERS)/withheld
	@$(BIN) --quiet --lang relay --relay-fs live $(OSLF_CALLERS)/Recheck-2-finish.json \
		$(OSLF_POLL_OBSERVATION) tests/oslf/graph_controls.metta > $(OSLF_CALLERS)/controls
	@grep -Fxq '[(RankChecks (Progress 12) Unknown Unknown Unknown Unknown)]' $(OSLF_CALLERS)/controls
	@grep -Fxq '[(LoopChecks (Loop 5 6) Unknown Unknown Unknown Unknown)]' $(OSLF_CALLERS)/controls
