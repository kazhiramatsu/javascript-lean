import Test262RegExpCursor


namespace JsProof.Objects.RegExpCore
#print axioms JsProof.Objects.RegExpCore.Before.refl
#print axioms JsProof.Objects.RegExpCore.Before.clear
#print axioms JsProof.Objects.RegExpCore.Before.store
#print axioms JsProof.Objects.RegExpCore.Before.trans
#print axioms JsProof.Objects.RegExpCore.Before.remaining
#print axioms JsProof.Objects.RegExpCore.Before.shorter
#print axioms JsProof.Objects.RegExpCore.Before.bounded
#print axioms JsProof.Objects.RegExpCore.Before.consumed
#print axioms JsProof.Objects.RegExpCore.Cursor.stored
#print axioms JsProof.Objects.RegExpCore.empty_forward
#print axioms JsProof.Objects.RegExpCore.Forward.either
#print axioms JsProof.Objects.RegExpCore.Forward.sequence
#print axioms JsProof.Objects.RegExpCore.Forward.capture
#print axioms JsProof.Objects.RegExpCore.Repeat.step_forward
#print axioms JsProof.Objects.RegExpCore.Repeat.frame_forward
#print axioms JsProof.Objects.RegExpCore.Repeat.loop_forward
#print axioms JsProof.Objects.RegExpCore.decreases
#print axioms JsProof.Objects.RegExpCore.Repeat.step_congruent
#print axioms JsProof.Objects.RegExpCore.Repeat.frame_congruent
#print axioms JsProof.Objects.RegExpCore.Repeat.stable
#print axioms JsProof.Objects.RegExpCore.Repeat.equation
#print axioms JsProof.Objects.RegExpCore.Repeat.forward
#print axioms JsProof.Objects.RegExpCore.Repeat.greedy_branch
#print axioms JsProof.Objects.RegExpCore.Repeat.lazy_branch
#print axioms JsProof.Objects.RegExpCore.zero_width
#print axioms JsProof.Objects.RegExpCore.one_unit
#print axioms JsProof.Objects.RegExpCore.character_forward
#print axioms JsProof.Objects.RegExpCore.anchor_forward
#print axioms JsProof.Objects.RegExpCore.compiled
#print axioms JsProof.Objects.RegExpCore.left_first
#print axioms JsProof.Objects.RegExpCore.backtrack
#print axioms JsProof.Objects.RegExpCore.matched
#print axioms JsProof.Objects.RegExpCore.repetition
#print axioms JsProof.Objects.RegExpCore.scanned
#print axioms JsProof.Objects.RegExpCore.scan_iff
#print axioms JsProof.Objects.RegExpCore.Scanned.bounds
#print axioms JsProof.Objects.RegExpCore.Scanned.sticky_start
#print axioms JsProof.Objects.RegExpCore.Scanned.earlier
#print axioms JsProof.Objects.RegExpCore.seek_iff
#print axioms JsProof.Objects.RegExpCore.bounded
#print axioms JsProof.Objects.RegExpCore.exact_last
#print axioms JsProof.Objects.RegExpCore.cells_length
#print axioms JsProof.Objects.RegExpCore.numbered
#print axioms JsProof.Objects.RegExpCore.disjoint
#print axioms JsProof.Objects.RegExpCore.element
#print axioms JsProof.Objects.RegExpCore.entries
#print axioms JsProof.Objects.RegExpCore.materialize_iff
#print axioms JsProof.Objects.RegExpCore.commit_iff
#print axioms JsProof.Objects.RegExpCore.run_iff
#print axioms JsProof.Objects.RegExpCore.unique
#print axioms JsProof.Objects.RegExpCore.reset
#print axioms JsProof.Objects.RegExpCore.readonly
#print axioms JsProof.Objects.RegExpCore.disabled
#print axioms JsProof.Objects.RegExpCore.direct
#print axioms JsProof.Objects.RegExpCore.dynamic
#print axioms JsProof.Objects.RegExpCore.unbranded
#print axioms JsProof.Objects.RegExpCore.exec_iff
#print axioms JsProof.Objects.RegExpCore.test_agrees
#print axioms JsProof.Objects.RegExpCore.Cursor.cleared
#print axioms JsProof.Objects.RegExpCore.Cursor.cleared_value
#print axioms JsProof.Objects.RegExpCore.Scanned.excludes
#print axioms JsProof.Objects.RegExpCore.Code.beyond
end JsProof.Objects.RegExpCore


namespace JsProof.Test262.RegExpScan
#print axioms JsProof.Test262.RegExpScan.newline
#print axioms JsProof.Test262.RegExpScan.first_width
#print axioms JsProof.Test262.RegExpScan.second_offset
#print axioms JsProof.Test262.RegExpScan.lex_stages
end JsProof.Test262.RegExpScan


namespace JsProof.Test262.RegExpSyntax
#print axioms JsProof.Test262.RegExpSyntax.descending
#print axioms JsProof.Test262.RegExpSyntax.duplicates
#print axioms JsProof.Test262.RegExpSyntax.no_unicode
end JsProof.Test262.RegExpSyntax


namespace JsProof.Test262.RegExpCursor
#print axioms JsProof.Test262.RegExpCursor.allocated
#print axioms JsProof.Test262.RegExpCursor.lookup
#print axioms JsProof.Test262.RegExpCursor.Context.branded
#print axioms JsProof.Test262.RegExpCursor.call_iff
#print axioms JsProof.Test262.RegExpCursor.invoked
#print axioms JsProof.Test262.RegExpCursor.locked
#print axioms JsProof.Test262.RegExpCursor.prepared
#print axioms JsProof.Test262.RegExpCursor.observed
#print axioms JsProof.Test262.RegExpCursor.checked
#print axioms JsProof.Test262.RegExpCursor.verified
#print axioms JsProof.Test262.RegExpCursor.pass_cut
end JsProof.Test262.RegExpCursor
