import Flowtract.GateRejections
import Flowtract.Delta
import Flowtract.Repository
import Flowtract.Assumption
import Flowtract.Lifecycle
import Flowtract.TestReplacement
import Flowtract.TrustBoundary
import Flowtract.Pipeline
import Flowtract.Sql.Exact
import Flowtract.Sql.CoreFns
import Flowtract.Core.Examples
import Flowtract.Sql.Examples
import Flowtract.Examples.Fixtures
import Flowtract.Examples.EndToEnd
import Flowtract.ReviewModel
import Flowtract.Examples.Review
import Flowtract.Examples.Report
import Flowtract.Obligations

/-!
# Flowtract.Traceability — requirements and the theorems that establish them

The list of **required theorems** of the current specification, by requirement
(`docs/requirements.md` v0.4, REQ-01 .. REQ-44) and by review finding. Every name is
resolved when this file is compiled, so a renamed or deleted theorem breaks the build;
`scripts/Audit.lean` additionally checks that each one is a theorem using allowed axioms
only, and prints the table.

`status` is the formalization status of the requirement (`docs/requirements-inventory.md`):
`C` complete for the current scope, `P` partial, `D` definitions only, `U` not formalized
yet (formalizable). A requirement with status `C` has at least one theorem; a `P`
requirement without one has only definitions and structural facts so far.

`findings` records, for each defect found by the independent reviews (RV-01 .. RV-16,
N-05, N-16), the **general theorems** that exclude it. They replace the former
example-based regression tests; the examples and the earlier specifications are in Git.
-/

namespace Flowtract.Traceability

structure Entry where
  id : String
  status : String
  theorems : List Lean.Name

def requirements : List Entry := [
  ⟨"REQ-01", "P", [``Flowtract.Authoring.blockers_eq_nil_iff, ``Flowtract.recordOk_iff, ``Flowtract.Authoring.Accepted.clause_cases, ``Flowtract.Authoring.Accepted.proposition_source, ``Flowtract.Authoring.Accepted.assumption_source, ``Flowtract.uncovered_clause_rejected, ``Flowtract.unsourced_proposition_rejected, ``Flowtract.unsourced_assumption_rejected, ``Flowtract.failed_example_rejected, ``Flowtract.gate_examples_sound, ``Flowtract.Authoring.satisfies_nonvacuous, ``Flowtract.Authoring.violates_nontrivial, ``Flowtract.record_not_stored_rejected, ``Flowtract.gate_iff]⟩,
  ⟨"REQ-02", "P", [``Flowtract.Authoring.closed_requires_human, ``Flowtract.Authoring.reopen_opens, ``Flowtract.Authoring.Accepted.question_human, ``Flowtract.Authoring.mem_blockers_questionNotClosed, ``Flowtract.open_question_rejected, ``Flowtract.question_without_human_decision_rejected, ``Flowtract.Review.question_shown]⟩,
  ⟨"REQ-03", "P", [``Flowtract.Review.viewOf_canonical, ``Flowtract.Review.canonicalOf_inj, ``Flowtract.Review.proposition_shown, ``Flowtract.Review.shown_proposition, ``Flowtract.Review.clauses_shown, ``Flowtract.Review.source_shown, ``Flowtract.Review.shown_ranges_cover_source, ``Flowtract.Review.assumptions_shown, ``Flowtract.Review.mem_sourcesOf, ``Flowtract.Review.mem_clauseView_items, ``Flowtract.Review.mem_clauseView_exclusions, ``Flowtract.Review.mem_notGuaranteed_excluded, ``Flowtract.Review.mem_notGuaranteed_success, ``Flowtract.Review.mem_propView_examples, ``Flowtract.Review.shown_is_proved, ``Flowtract.Review.shown_is_approved, ``Flowtract.Review.status_ready_iff, ``Flowtract.Review.gate_status]⟩,
  ⟨"REQ-04", "P", [``Flowtract.approvalOk_iff, ``Flowtract.unapproved_rejected, ``Flowtract.Lifecycle.edit_invalidates, ``Flowtract.Lifecycle.approved_stable, ``Flowtract.Lifecycle.no_acceptance_without_human, ``Flowtract.altered_subject_rejected, ``Flowtract.edited_after_approval_rejected, ``Flowtract.changed_after_approval_rejected, ``Flowtract.record_not_stored_rejected, ``Flowtract.gate_accepted, ``Flowtract.approval_binds_subject, ``Flowtract.Review.approvalState_approved_iff]⟩,
  ⟨"REQ-05", "U", []⟩,
  ⟨"REQ-06", "C", [``Flowtract.Dependency.checkClosure_closed, ``Flowtract.Dependency.checkClosure_acyclic, ``Flowtract.Dependency.checkClosure_refs, ``Flowtract.Dependency.checkClosure_unique_names, ``Flowtract.versionOk_iff, ``Flowtract.gate_version_sound, ``Flowtract.missing_graph_rejected, ``Flowtract.closure_mismatch_rejected]⟩,
  ⟨"REQ-07", "C", [``Flowtract.Sql.lowerQ_sound, ``Flowtract.Sql.lowerE_iff, ``Flowtract.Sql.Expr.type_sound, ``Flowtract.Sql.Expr.type_progress, ``Flowtract.Sql.Expr.exact_sem, ``Flowtract.Sql.lowerE_supported, ``Flowtract.Sql.lowerE_typeOf, ``Flowtract.Sql.lowerQ_fails, ``Flowtract.gate_semantics_lowered, ``Flowtract.Pipeline.dagLowering_sound, ``Flowtract.Sql.Examples.badLower_unsound]⟩,
  ⟨"REQ-08", "P", [``Flowtract.proved_semantics, ``Flowtract.proved_goal_generated, ``Flowtract.substitution_error, ``Flowtract.denote_weaken]⟩,
  ⟨"REQ-09", "C", [``Flowtract.unapproved_assumption_not_proved, ``Flowtract.classify_conditional_iff, ``Flowtract.type_mismatch_rejected]⟩,
  ⟨"REQ-10", "P", [``Flowtract.Assumption.check_sound, ``Flowtract.Assumption.check_complete, ``Flowtract.Assumption.checks_establish, ``Flowtract.snapshotOk_iff, ``Flowtract.incomplete_snapshot_rejected, ``Flowtract.conflicting_check_rejected, ``Flowtract.releaseGate_semantic_sound, ``Flowtract.preservation_assumption_unchecked_rejected, ``Flowtract.CheckSql.dataPass, ``Flowtract.CheckSql.dataFail, ``Flowtract.CheckSql.checkers_data_sound, ``Flowtract.CheckSql.release_post_on_snapshot]⟩,
  ⟨"REQ-11", "P", [``Flowtract.partialCorrect_iff_no_postViolation, ``Flowtract.totalSuccess_iff_no_successViolation, ``Flowtract.classify_refuted_iff, ``Flowtract.conflict_implies_unsound, ``Flowtract.Review.refutation_sound, ``Flowtract.Review.refutation_complete, ``Flowtract.Review.refutation_not_minimal, ``Flowtract.Review.refutation_formal_only]⟩,
  ⟨"REQ-12", "C", [``Flowtract.contradiction_invalid, ``Flowtract.approved_unwitnessed_not_accepted, ``Flowtract.search_failure_unknown, ``Flowtract.mismatch_or_audit_failure_error]⟩,
  ⟨"REQ-13", "C", [``Flowtract.mismatch_or_audit_failure_error]⟩,
  ⟨"REQ-14", "P", [``Flowtract.reusable_sound, ``Flowtract.closure_change_blocks_reuse, ``Flowtract.semantics_change_blocks_reuse, ``Flowtract.stale_rejected, ``Flowtract.stale_tools_rejected, ``Flowtract.stale_reqCommit_rejected, ``Flowtract.proved_evidence_bound]⟩,
  ⟨"REQ-15", "P", [``Flowtract.reusable_sound, ``Flowtract.closure_change_blocks_reuse, ``Flowtract.semantics_change_blocks_reuse, ``Flowtract.tool_change_blocks_reuse, ``Flowtract.reqCommit_change_blocks_reuse]⟩,
  ⟨"REQ-16", "P", [``Flowtract.mkReport_decision, ``Flowtract.mkReport_proofGate, ``Flowtract.mkReport_releaseGate, ``Flowtract.mkReport_failed_nil, ``Flowtract.mkReport_obligations, ``Flowtract.mkReport_proved_sound, ``Flowtract.mkReport_pass, ``Flowtract.mkReport_assumptions, ``Flowtract.mkReport_tests, ``Flowtract.conclusion_proved_iff, ``Flowtract.conclusion_unsupported_iff, ``Flowtract.conclusion_noEvidence, ``Flowtract.conclusion_conflicting, ``Flowtract.attempt_reported, ``Flowtract.checkStatus_confirmed_sound, ``Flowtract.checkStatus_violated_sound, ``Flowtract.present_report, ``Flowtract.present_notes, ``Flowtract.Obligations.report_refines_decision, ``Flowtract.Examples.ReportExample.released_obligations, ``Flowtract.Examples.ReportExample.proved_but_not_released, ``Flowtract.Examples.ReportExample.not_attempted, ``Flowtract.mkReport_aspects, ``Flowtract.mkReport_proofGate_aspects, ``Flowtract.mkReport_approval, ``Flowtract.conclusion_ignores_approval, ``Flowtract.mkReport_counterexamples]⟩,
  ⟨"REQ-17", "C", [``Flowtract.gate_iff, ``Flowtract.releaseGate_iff, ``Flowtract.ciDecision_sound, ``Flowtract.unattested_residual_rejected, ``Flowtract.missing_policy_rejected]⟩,
  ⟨"REQ-18", "P", []⟩,
  ⟨"REQ-19", "U", []⟩,
  ⟨"REQ-20", "U", []⟩,
  ⟨"REQ-21", "U", []⟩,
  ⟨"REQ-22", "P", [``Flowtract.gate_iff]⟩,
  ⟨"REQ-23", "C", [``Flowtract.partialCorrect_of_noSuccess, ``Flowtract.goalKind_inj]⟩,
  ⟨"REQ-24", "C", [``Flowtract.empty_rejected, ``Flowtract.gate_full_complete, ``Flowtract.gate_delta_complete, ``Flowtract.exclusion_rejected, ``Flowtract.requirementsOk_iff]⟩,
  ⟨"REQ-25", "C", [``Flowtract.vacuous_of_unsatisfiable, ``Flowtract.approved_unwitnessed_not_accepted, ``Flowtract.contradiction_invalid, ``Flowtract.proved_semantics]⟩,
  ⟨"REQ-26", "C", [``Flowtract.gate_version_sound, ``Flowtract.unsupported_kind_rejected, ``Flowtract.unsupported_config_rejected]⟩,
  ⟨"REQ-27", "P", [``Flowtract.replacement_sound_partial, ``Flowtract.replacement_sound_total, ``Flowtract.testOmittable_sound, ``Flowtract.no_omission_without_release, ``Flowtract.no_omission_without_success, ``Flowtract.omissionBlockers_eq_nil_iff, ``Flowtract.mkReport_tests, ``Flowtract.mkReport_assumptions]⟩,
  ⟨"REQ-28", "P", [``Flowtract.search_failure_unknown]⟩,
  ⟨"REQ-29", "C", [``Flowtract.proved_goal_generated, ``Flowtract.substitution_error, ``Flowtract.substitution_rejected, ``Flowtract.Lifecycle.no_acceptance_without_human, ``Flowtract.unapproved_rejected]⟩,
  ⟨"REQ-30", "U", []⟩,
  ⟨"REQ-31", "P", [``Flowtract.Sql.lowerQ_sound, ``Flowtract.Sql.lowerE_supported, ``Flowtract.Sql.Examples.unknown_function_rejected, ``Flowtract.Sql.Examples.uncovered_signature_rejected, ``Flowtract.unsupported_closure_rejected, ``Flowtract.unsupported_call_rejected, ``Flowtract.order_dependent_rejected, ``Flowtract.requirementVerdict_unsupported, ``Flowtract.Sql.lowerQ_isSome_iff, ``Flowtract.Sql.Expr.supported_iff, ``Flowtract.nodeSupport_supported_iff, ``Flowtract.mem_unsupportedCalls, ``Flowtract.closure_supported_nodes, ``Flowtract.closure_unsupported_located, ``Flowtract.column_type_mismatch_rejected, ``Flowtract.gate_columns_typed]⟩,
  ⟨"REQ-32", "P", [``Flowtract.Pipeline.exactDag_run, ``Flowtract.Pipeline.exactDag_det, ``Flowtract.Sql.FnSem.deterministic_unique, ``Flowtract.Sql.Examples.conn_absorbs_error]⟩,
  ⟨"REQ-33", "P", [``Flowtract.Sql.Registry.supportTable_complete, ``Flowtract.Sql.SigSpec.support_full, ``Flowtract.Sql.SupportRecord.not_shown_without_proof, ``Flowtract.Sql.FnSpec.level_full_iff, ``Flowtract.Sql.FnSpec.incomplete_not_full, ``Flowtract.Sql.Registry.supportTable_not_implemented, ``Flowtract.Sql.FnSpec.completeness_reviewed_iff, ``Flowtract.mkReport_support]⟩,
  ⟨"REQ-34", "P", [``Flowtract.Sql.lowerQ_sound, ``Flowtract.Sql.lowerE_supported, ``Flowtract.supportOk_iff, ``Flowtract.unsupported_closure_rejected]⟩,
  ⟨"REQ-35", "C", [``Flowtract.preservationOk_iff, ``Flowtract.modeReqOk_iff, ``Flowtract.gate_semantic_sound, ``Flowtract.gate_real_preservation, ``Flowtract.missing_preservation_statement_rejected, ``Flowtract.invalid_preservation_rejected, ``Flowtract.missing_preservation_rejected]⟩,
  ⟨"REQ-36", "C", [``Flowtract.gate_baseline_sound, ``Flowtract.baseline_mismatch_rejected, ``Flowtract.missing_baseline_rejected]⟩,
  ⟨"REQ-37", "C", [``Flowtract.Repository.changed_in_delta, ``Flowtract.Repository.delta_in_new, ``Flowtract.gate_delta_complete]⟩,
  ⟨"REQ-38", "P", [``Flowtract.gate_real_preservation, ``Flowtract.Pipeline.twoStage_equiv, ``Flowtract.missing_conformance_rejected]⟩,
  ⟨"REQ-39", "P", [``Flowtract.intentional_change_preserved, ``Flowtract.intentional_change_not_full]⟩,
  ⟨"REQ-40", "C", [``Flowtract.coverage_transfer, ``Flowtract.delta_not_full, ``Flowtract.preservation_without_baseline_proof, ``Flowtract.inherited_sound, ``Flowtract.unconfirmed_not_inherited, ``Flowtract.full_inherits_nothing]⟩,
  ⟨"REQ-41", "P", [``Flowtract.inheritanceReport_complete, ``Flowtract.mkReport_inheritance, ``Flowtract.preservationReport_ok, ``Flowtract.preservation_unsupported, ``Flowtract.inherited_sound, ``Flowtract.unconfirmed_not_inherited, ``Flowtract.Review.refutation_sound]⟩,
  ⟨"REQ-42", "P", [``Flowtract.reusable_sound, ``Flowtract.closure_change_blocks_reuse, ``Flowtract.tool_change_blocks_reuse, ``Flowtract.reqCommit_change_blocks_reuse]⟩,
  ⟨"REQ-43", "P", [``Flowtract.Repository.checkTransition_iff, ``Flowtract.Repository.removal_requires_retire, ``Flowtract.Repository.foreign_record_rejected, ``Flowtract.Repository.ineffective_record_rejected]⟩,
  ⟨"REQ-44", "P", [``Flowtract.stale_reqCommit_rejected, ``Flowtract.reqCommit_change_blocks_reuse, ``Flowtract.attempt_reported]⟩
]

def findings : List Entry := [
  ⟨"RV-01: preservation is mandatory in delta / equivalence mode", "C", [``Flowtract.missing_baseline_rejected, ``Flowtract.missing_preservation_rejected, ``Flowtract.missing_preservation_statement_rejected, ``Flowtract.invalid_preservation_rejected, ``Flowtract.preservationOk_iff]⟩,
  ⟨"RV-02: verdicts are recomputed from artifacts by checkers", "C", [``Flowtract.proved_semantics, ``Flowtract.observeWith_proved, ``Flowtract.stale_rejected, ``Flowtract.gate_semantic_sound]⟩,
  ⟨"RV-03: satisfiability of the used set and of the approved set", "C", [``Flowtract.approved_unwitnessed_not_accepted, ``Flowtract.contradiction_invalid, ``Flowtract.unapproved_assumption_not_proved, ``Flowtract.classify_proved_iff, ``Flowtract.classify_conditional_iff]⟩,
  ⟨"RV-04: change versus retirement of requirements", "C", [``Flowtract.Repository.removal_requires_retire, ``Flowtract.Repository.foreign_record_rejected, ``Flowtract.Repository.ineffective_record_rejected, ``Flowtract.Repository.checkTransition_iff]⟩,
  ⟨"RV-05: over-approximation and equivalence", "C", [``Flowtract.overapprox_equiv_not_real, ``Flowtract.inexact_rejected, ``Flowtract.preserves_real_of_exact]⟩,
  ⟨"RV-06: cycles, duplicates, ambiguous references, self-reference", "C", [``Flowtract.Dependency.checkClosure_acyclic, ``Flowtract.Dependency.checkClosure_unique_names, ``Flowtract.Dependency.checkClosure_refs, ``Flowtract.Dependency.checkClosure_closed, ``Flowtract.duplicate_keys_rejected]⟩,
  ⟨"RV-07: conflicting evidence", "C", [``Flowtract.conflicting_evidence_rejected, ``Flowtract.conflicting_check_rejected, ``Flowtract.conflict_implies_unsound]⟩,
  ⟨"RV-08: assumptions of the preservation proof", "C", [``Flowtract.pres_proved_semantics, ``Flowtract.invalid_preservation_rejected, ``Flowtract.preservation_assumption_unchecked_rejected, ``Flowtract.releaseGate_semantic_sound]⟩,
  ⟨"RV-09: dependency closure bound to the identity", "C", [``Flowtract.gate_version_sound, ``Flowtract.closure_mismatch_rejected, ``Flowtract.missing_graph_rejected, ``Flowtract.versionOk_iff]⟩,
  ⟨"RV-10: required set equals the active requirement set", "C", [``Flowtract.requirementsOk_iff, ``Flowtract.exclusion_rejected, ``Flowtract.gate_full_complete, ``Flowtract.gate_delta_complete]⟩,
  ⟨"RV-11: release inputs are verified attestations", "C", [``Flowtract.unattested_residual_rejected, ``Flowtract.missing_policy_rejected, ``Flowtract.policyOk_iff, ``Flowtract.releaseGate_semantic_sound]⟩,
  ⟨"N-05: the gates are sound and complete", "C", [``Flowtract.gate_iff, ``Flowtract.releaseGate_iff]⟩,
  ⟨"RV-12: proof obligations are generated, not chosen", "C", [``Flowtract.proved_goal_generated, ``Flowtract.substitution_rejected, ``Flowtract.substitution_error, ``Flowtract.genGoal_inj, ``Flowtract.goalKind_inj, ``Flowtract.type_mismatch_rejected]⟩,
  ⟨"RV-13: the baseline is a fully identified, registered version", "C", [``Flowtract.gate_baseline_sound, ``Flowtract.baseline_mismatch_rejected, ``Flowtract.missing_baseline_rejected]⟩,
  ⟨"RV-14: exactness of whole DAGs", "C", [``Flowtract.inexact_rejected, ``Flowtract.exactOk_iff, ``Flowtract.gate_real_preservation]⟩,
  ⟨"RV-15: execution modes", "C", [``Flowtract.unsupported_kind_rejected, ``Flowtract.unsupported_config_rejected]⟩,
  ⟨"RV-16: what a delta pass does and does not guarantee", "C", [``Flowtract.coverage_transfer, ``Flowtract.preservation_without_baseline_proof, ``Flowtract.delta_not_full]⟩,
  ⟨"N-16: snapshot identification and context binding", "C", [``Flowtract.incomplete_snapshot_rejected, ``Flowtract.snapshotOk_iff, ``Flowtract.releaseGate_semantic_sound]⟩,
  ⟨"non-vacuity: the gate conditions are satisfiable with sound checkers", "C", [``Flowtract.Examples.gates_satisfiable]⟩
]

/-- Connection gaps found by the requirement inventory (G-1 .. G-10, N-20, N-25) and the
theorems that close them. G-7 (requirement history) is still open. -/
def gaps : List Entry := [
  ⟨"G-1 / G-8: evidence is bound to tool versions and requirement commit", "C", [``Flowtract.stale_tools_rejected, ``Flowtract.stale_reqCommit_rejected, ``Flowtract.tool_change_blocks_reuse, ``Flowtract.reqCommit_change_blocks_reuse, ``Flowtract.proved_evidence_bound]⟩,
  ⟨"G-2: the natural-language source is part of the approval subject", "C", [``Flowtract.Authoring.Accepted.proposition_source, ``Flowtract.record_not_stored_rejected, ``Flowtract.altered_subject_rejected, ``Flowtract.approval_binds_subject, ``Flowtract.changed_after_approval_rejected]⟩,
  ⟨"G-3: lifecycle, approval and gate are connected", "C", [``Flowtract.unapproved_rejected, ``Flowtract.edited_after_approval_rejected, ``Flowtract.approved_is_current, ``Flowtract.gate_accepted, ``Flowtract.accepted_requires_gate]⟩,
  ⟨"G-4: data-check soundness derived from the generated check query", "C", [``Flowtract.Assumption.check_result_empty, ``Flowtract.CheckSql.dataPass, ``Flowtract.CheckSql.dataFail, ``Flowtract.CheckSql.checkers_data_sound]⟩,
  ⟨"G-5: test replacement derived from the gate inputs", "C", [``Flowtract.testOmittable_sound, ``Flowtract.no_omission_without_release, ``Flowtract.no_omission_without_success]⟩,
  ⟨"G-9: general rejection theorems", "C", [``Flowtract.altered_subject_rejected, ``Flowtract.missing_graph_rejected, ``Flowtract.closure_mismatch_rejected, ``Flowtract.exclusion_rejected, ``Flowtract.missing_preservation_statement_rejected, ``Flowtract.invalid_preservation_rejected, ``Flowtract.stale_rejected, ``Flowtract.preservation_assumption_unchecked_rejected]⟩,
  ⟨"G-10: inherited requirements need their own assumptions confirmed", "C", [``Flowtract.inherited_sound, ``Flowtract.unconfirmed_not_inherited, ``Flowtract.full_inherits_nothing, ``Flowtract.inheritanceReport_complete]⟩,
  ⟨"N-20: catalog conformance is an approved, checked assumption", "C", [``Flowtract.conformanceOk_iff, ``Flowtract.missing_conformance_rejected, ``Flowtract.gate_real_preservation]⟩,
  ⟨"N-25: a non-trivial requirement from SQL to release", "C", [``Flowtract.Examples.EndToEnd.pipeline_correct, ``Flowtract.Examples.EndToEnd.c_sound, ``Flowtract.Examples.EndToEnd.gate_passes, ``Flowtract.Examples.EndToEnd.release_passes, ``Flowtract.Examples.EndToEnd.real_run_correct, ``Flowtract.Examples.EndToEnd.test_holds, ``Flowtract.Examples.EndToEnd.assumption_needed]⟩,
  ⟨"F1-RV-01: one gate — approval, sources, provenance and conformance are conditions of the official gates", "C", [``Flowtract.gate_iff, ``Flowtract.releaseGate_iff, ``Flowtract.gate_semantic_sound, ``Flowtract.gate_real_preservation, ``Flowtract.Obligations.gate_refines_sound, ``Flowtract.Examples.gates_satisfiable]⟩,
  ⟨"F1-RV-02: provenance per evidence kind; a proof check never depends on the recorded binding", "C", [``Flowtract.bindingsOk_iff, ``Flowtract.verdict_ignores_binding, ``Flowtract.presVerdict_ignores_binding, ``Flowtract.rebinding_cannot_forge, ``Flowtract.proved_evidence_bound, ``Flowtract.stale_preservation_rejected, ``Flowtract.baseline_binding_of_baseline_commit, ``Flowtract.foreign_baseline_evidence_rejected, ``Flowtract.Examples.baseline_evidence_usable]⟩,
  ⟨"F1-RV-03: test omission bound to the registered test; inheritance bound to the release gate", "C", [``Flowtract.testOmittable_sound, ``Flowtract.unresolved_test_not_omittable, ``Flowtract.foreign_test_not_omittable, ``Flowtract.no_omission_without_release, ``Flowtract.no_omission_without_success, ``Flowtract.inherited_sound, ``Flowtract.inherited_requires_release, ``Flowtract.no_inheritance_without_release, ``Flowtract.unconfirmed_not_inherited]⟩,
  ⟨"G0: registry core — consistency obligations give typing, totality and uniqueness of results for every entry", "C", [``Flowtract.Sql.Registry.apply_typed, ``Flowtract.Sql.Registry.apply_total, ``Flowtract.Sql.FnSem.deterministic_unique, ``Flowtract.Sql.core_consistent, ``Flowtract.Sql.core_includesCore]⟩,
  ⟨"G0: SAFE. catches exactly the listed errors of the function itself (CP-03)", "C", [``Flowtract.Sql.safe_no_caught_error, ``Flowtract.Sql.safe_uncaught_remains, ``Flowtract.Sql.safe_success, ``Flowtract.Sql.safe_arg_error, ``Flowtract.Sql.safe_abs_min]⟩,
  ⟨"G0: one expression language — type soundness, progress, exact fragment, lowering, for every consistent registry", "C", [``Flowtract.Sql.Expr.type_sound, ``Flowtract.Sql.Expr.type_progress, ``Flowtract.Sql.Expr.exact_sem, ``Flowtract.Sql.exact_sem, ``Flowtract.Sql.exact_deterministic, ``Flowtract.Sql.sql_preservation_transfer, ``Flowtract.Sql.lowerE_iff, ``Flowtract.Sql.lowerQ_sound, ``Flowtract.Sql.success_of_rowFun]⟩,
  ⟨"G0: typed catalog — exact DAGs keep the schemas", "C", [``Flowtract.Pipeline.stepExact_schema, ``Flowtract.Pipeline.exactDag_run, ``Flowtract.Pipeline.exactDag_det, ``Flowtract.Pipeline.dag_preservation_transfer]⟩,
  ⟨"G0-RV-01: the whole closure must resolve, lower and type-check in every mode; untranslatable is UNSUPPORTED, not UNKNOWN", "C", [``Flowtract.gate_iff, ``Flowtract.supportOk_iff, ``Flowtract.closureStatus_supported_iff, ``Flowtract.unsupported_closure_rejected, ``Flowtract.unsupported_baseline_rejected, ``Flowtract.unlowerable_node_rejected, ``Flowtract.order_dependent_rejected, ``Flowtract.unsupported_call_rejected, ``Flowtract.gate_closure_supported, ``Flowtract.gate_semantics_lowered, ``Flowtract.requirementVerdict_unsupported, ``Flowtract.requirementVerdict_supported]⟩,
  ⟨"G0-RV-02: every call carries its resolved signature; types survive source semantics, IR and entry semantics", "C", [``Flowtract.Sql.Expr.type_sound, ``Flowtract.Sql.Expr.type_progress, ``Flowtract.Sql.lowerE_typeOf, ``Flowtract.Sql.lowerE_iff, ``Flowtract.Sql.lowerQ_sound, ``Flowtract.Sql.Registry.apply_typed, ``Flowtract.Sql.Registry.apply_total]⟩,
  ⟨"G0-RV-03: support status per signature; a function is fully supported only if its signature list is complete and every signature is", "C", [``Flowtract.Sql.Registry.supportTable_complete, ``Flowtract.Sql.SigSpec.support_full, ``Flowtract.Sql.FnSpec.level_full_iff, ``Flowtract.Sql.FnSpec.incomplete_not_full, ``Flowtract.Sql.Examples.uncovered_signature_rejected]⟩,
  ⟨"G0-RV-04: one calling convention for functions and forms; error kinds preserved by lowering", "C", [``Flowtract.Sql.conn_sem, ``Flowtract.Sql.Registry.apply_eager, ``Flowtract.Sql.Registry.apply_form, ``Flowtract.Sql.SigSpec.exactFn_spec, ``Flowtract.Sql.lowerQ_fails, ``Flowtract.Sql.lowerCore_fails]⟩,
  ⟨"G0-RV-05: resolution is unique, competing entries are rejected, and the order of registration never matters", "C", [``Flowtract.Sql.only?_eq_some, ``Flowtract.Sql.only?_perm, ``Flowtract.Sql.FnSpec.resolve_unique, ``Flowtract.Sql.FnSpec.resolve_conflict, ``Flowtract.Sql.FnSpec.resolve_perm, ``Flowtract.Sql.Registry.find_perm, ``Flowtract.Sql.Registry.entry_perm, ``Flowtract.Sql.Registry.entry_reorder_sigs, ``Flowtract.Sql.Registry.apply_perm, ``Flowtract.Sql.Registry.apply_reorder_sigs, ``Flowtract.Sql.Examples.conflicting_signatures_rejected, ``Flowtract.Sql.Expr.type_sound, ``Flowtract.Sql.Expr.type_progress, ``Flowtract.Sql.lowerQ_sound, ``Flowtract.Sql.Expr.exact_sem]⟩,
  ⟨"F2-1: source text and Lean propositions correspond — every proposition and every assumption has a source clause; the correspondence shown is the recorded one", "C", [``Flowtract.Authoring.Accepted.proposition_source, ``Flowtract.Authoring.Accepted.assumption_source, ``Flowtract.unsourced_proposition_rejected, ``Flowtract.unsourced_assumption_rejected, ``Flowtract.Review.mem_sourcesOf, ``Flowtract.Review.mem_clauseView_items]⟩,
  ⟨"F2-2: coverage of the source — every clause is formalized or explicitly excluded, never both", "C", [``Flowtract.Authoring.Accepted.clause_cases, ``Flowtract.Authoring.mem_blockers_clauseUncovered, ``Flowtract.uncovered_clause_rejected, ``Flowtract.Authoring.blockers_eq_nil_iff, ``Flowtract.Review.clauses_shown]⟩,
  ⟨"F2-3: assumptions, guarantees and non-guarantees are explicit", "C", [``Flowtract.Review.proposition_shown, ``Flowtract.Review.assumptions_shown, ``Flowtract.Review.mem_notGuaranteed_excluded, ``Flowtract.Review.mem_notGuaranteed_success, ``Flowtract.Authoring.outOfScope_outside, ``Flowtract.Authoring.satisfies_nonvacuous, ``Flowtract.Authoring.violates_nontrivial]⟩,
  ⟨"F2-4: undecided and ambiguous points — only a human closes a question; an undecided question blocks the gate", "C", [``Flowtract.Authoring.closed_requires_human, ``Flowtract.open_question_rejected, ``Flowtract.question_without_human_decision_rejected, ``Flowtract.Authoring.mem_blockers_questionNotClosed, ``Flowtract.Review.question_shown]⟩,
  ⟨"F2-5: human approval of the whole subject; any change makes it lapse", "C", [``Flowtract.changed_after_approval_rejected, ``Flowtract.approval_binds_subject, ``Flowtract.altered_subject_rejected, ``Flowtract.edited_after_approval_rejected, ``Flowtract.Lifecycle.no_acceptance_without_human, ``Flowtract.Review.approvalState_approved_iff, ``Flowtract.Review.status_ready_iff, ``Flowtract.Review.gate_status]⟩,
  ⟨"F2-6: the view is a faithful function of the approval subject — what is shown is what is proved and approved", "C", [``Flowtract.Review.canonicalOf_inj, ``Flowtract.Review.proposition_shown, ``Flowtract.Review.shown_proposition, ``Flowtract.Review.shown_is_proved, ``Flowtract.Review.shown_is_approved, ``Flowtract.Review.refutation_sound, ``Flowtract.Review.refutation_complete]⟩,
  ⟨"F2-7: explanations are kept apart from what is derived from the Lean source of truth", "C", [``Flowtract.Review.viewOf_canonical, ``Flowtract.Review.shown_annotation_current, ``Flowtract.Review.mem_stale, ``Flowtract.Review.annotation_placed, ``Flowtract.Review.independent_iff, ``Flowtract.Obligations.view_refines_canonical]⟩,
  ⟨"F2-8: the review display of a non-trivial business requirement", "C", [``Flowtract.Examples.ReviewExample.propositions_shown, ``Flowtract.Examples.ReviewExample.clauses_shown, ``Flowtract.Examples.ReviewExample.not_guaranteed_shown, ``Flowtract.Examples.ReviewExample.questions_shown, ``Flowtract.Examples.ReviewExample.commentary_shown, ``Flowtract.Examples.ReviewExample.status_shown, ``Flowtract.Examples.ReviewExample.undecided_is_blocked, ``Flowtract.Examples.ReviewExample.change_after_approval_lapses, ``Flowtract.Examples.ReviewExample.requirement_constrains_output, ``Flowtract.Examples.ReviewExample.source_shown, ``Flowtract.Examples.EndToEnd.gate_passes]⟩,
  ⟨"F2-RV-01: the whole source text is part of the approval subject; the clauses tile it, each with its range; no text is lost in the division", "C", [``Flowtract.Authoring.Accepted.clause_range, ``Flowtract.Authoring.not_accepted_of_text_lost, ``Flowtract.Authoring.mem_ranges, ``Flowtract.Authoring.ranges_clauses, ``Flowtract.Authoring.concat_append, ``Flowtract.Authoring.blockers_eq_nil_iff, ``Flowtract.source_text_lost_rejected, ``Flowtract.Review.source_shown, ``Flowtract.Review.shown_ranges_cover_source, ``Flowtract.Review.clauses_shown, ``Flowtract.changed_after_approval_rejected]⟩,
  ⟨"F2-RV-02: an explanation is current only for exactly the proposition view and definitions it was written for", "C", [``Flowtract.Review.shown_annotation_current, ``Flowtract.Review.current_binds, ``Flowtract.Review.stale_of_change, ``Flowtract.Review.mem_stale, ``Flowtract.Review.annotation_placed, ``Flowtract.Review.viewOf_canonical]⟩,
  ⟨"F2-RV-03: kinds of guarantee with their own statements and assumptions; coverage by a success obligation is shown only where it follows", "C", [``Flowtract.Review.success_covered_sound, ``Flowtract.Review.successCovered_iff, ``Flowtract.Review.mem_successObligations, ``Flowtract.Review.mem_notGuaranteed_success, ``Flowtract.Review.proposition_shown]⟩,
  ⟨"G-6 / F3-1: the report is computed from the gate inputs and its decision is the decision of the gate", "C", [``Flowtract.mkReport_decision, ``Flowtract.gate_eq_conditions, ``Flowtract.releaseGate_eq_conditions, ``Flowtract.mkReport_failed_nil, ``Flowtract.mkReport_pass, ``Flowtract.Obligations.report_refines_decision]⟩,
  ⟨"F3-2: proved, unsupported, no evidence, conflicting and not proved are distinct conclusions; every attempt is reported with the gate's verdict", "C", [``Flowtract.conclusion_proved_iff, ``Flowtract.conclusion_unsupported_iff, ``Flowtract.conclusion_noEvidence, ``Flowtract.conclusion_conflicting, ``Flowtract.conclusion_proved_sound, ``Flowtract.attempt_reported, ``Flowtract.mkReport_obligations, ``Flowtract.obligations_all_proved]⟩,
  ⟨"F3-3: formal proof and checks on real data are separate results", "C", [``Flowtract.checkStatus_confirmed_iff, ``Flowtract.checkStatus_confirmed_sound, ``Flowtract.checkStatus_violated_sound, ``Flowtract.assumptionsConfirmed_iff, ``Flowtract.mkReport_assumptions, ``Flowtract.Examples.ReportExample.proved_but_not_released]⟩,
  ⟨"F3-4: inherited and not inheritable existing requirements with reasons; preservation as the gate checks it", "C", [``Flowtract.mkReport_inheritance, ``Flowtract.inheritanceReport_complete, ``Flowtract.inherited_sound, ``Flowtract.unconfirmed_not_inherited, ``Flowtract.no_inheritance_without_release, ``Flowtract.preservationReport_ok, ``Flowtract.preservation_unsupported]⟩,
  ⟨"F3-5: test omission and the checks that remain", "C", [``Flowtract.omissionBlockers_eq_nil_iff, ``Flowtract.mkReport_tests, ``Flowtract.mkReport_assumptions, ``Flowtract.policyOk_eq_report, ``Flowtract.testOmittable_sound]⟩,
  ⟨"F3-6: support is classified totally and exactly, per node and per resolved signature; support tables per signature and per function", "C", [``Flowtract.Sql.lowerQ_isSome_iff, ``Flowtract.Sql.Expr.supported_iff, ``Flowtract.Sql.lowerE_of_supported, ``Flowtract.nodeSupport_supported_iff, ``Flowtract.nodeSupport_unresolved_iff, ``Flowtract.mem_unsupportedCalls, ``Flowtract.closure_supported_nodes, ``Flowtract.closure_unsupported_located, ``Flowtract.mkReport_support, ``Flowtract.Sql.Registry.supportTable_complete, ``Flowtract.Sql.FnSpec.completeness_reviewed_iff]⟩,
  ⟨"F3-7: a requirement's declared columns are compared with the typed schema of the target, types included", "C", [``Flowtract.column_type_mismatch_rejected, ``Flowtract.gate_columns_typed, ``Flowtract.reqTypeOk_iff, ``Flowtract.type_mismatch_rejected]⟩,
  ⟨"F3-8: counterexamples name the target table, are shown only for supported closures, never as minimal", "C", [``Flowtract.Review.refutation_sound, ``Flowtract.Review.refutation_complete, ``Flowtract.Review.refutation_not_minimal, ``Flowtract.Review.requirementVerdict_refuted]⟩,
  ⟨"F3-9: specification maturity is not implementation maturity", "C", [``Flowtract.Sql.Registry.supportTable_not_implemented, ``Flowtract.Sql.SupportRecord.not_shown_without_proof, ``Flowtract.mkReport_support]⟩,
  ⟨"F3-10: explanations are placed next to the report and cannot change it", "C", [``Flowtract.present_report, ``Flowtract.present_notes, ``Flowtract.Examples.ReportExample.note_bound]⟩,
  ⟨"F3-RV-01: formal proof, approval, consistency, provenance, data checks, proof gate and release gate are shown independently", "C", [``Flowtract.conclusion_ignores_approval, ``Flowtract.mkReport_aspects, ``Flowtract.mkReport_proofGate_aspects, ``Flowtract.mkReport_approval, ``Flowtract.attempt_reported, ``Flowtract.verdict_ignores_binding, ``Flowtract.mkReport_assumptions, ``Flowtract.mkReport_proofGate, ``Flowtract.mkReport_releaseGate, ``Flowtract.Examples.ReportExample.proved_but_not_approved, ``Flowtract.Examples.ReportExample.released_aspects]⟩,
  ⟨"F3-RV-02: counterexamples of the formal model are never shown as realizable; violations observed on real data are a separate result; the closure is not a diagnosis", "C", [``Flowtract.Review.refutation_formal_only, ``Flowtract.Review.refutation_sound, ``Flowtract.Review.refutation_not_minimal, ``Flowtract.mkReport_counterexamples, ``Flowtract.checkStatus_violated_sound]⟩,
  ⟨"F3-RV-03: a function is shown as fully supported only with a reviewed completeness claim; semantics scope, claim, review, implementation and its proof are separate", "C", [``Flowtract.Sql.FnSpec.level_full_iff, ``Flowtract.Sql.FnSpec.unreviewed_not_full, ``Flowtract.Sql.FnSpec.incomplete_not_full, ``Flowtract.Sql.Registry.functionTable_full, ``Flowtract.Sql.Registry.functionTable_not_implemented, ``Flowtract.Sql.FnSpec.completeness_reviewed_iff, ``Flowtract.mkReport_support, ``Flowtract.Examples.ReportExample.released_support]⟩
]

end Flowtract.Traceability
