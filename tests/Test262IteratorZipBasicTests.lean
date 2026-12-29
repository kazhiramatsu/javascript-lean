import Test262Reflexivity
import Test262IteratorZipBasic

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IteratorZipBasic.Checks
open Objects Values

open GeneratorMeta (ascii)

open GeneratorMeta (str key)
open Iteration.Zip

def series (n : Nat) : Trial := ⟨.explicit (ascii "longest"),.numbers 36,.numbers n⟩
def proxy (front : String) : Trial :=
  ⟨.explicit (ascii "longest"),.proxy (ascii "k_"),.label (ascii front)⟩
def sparse (j : Nat) : Trial :=
  ⟨.explicit (ascii "longest"),.fields [(key "prop_1",str "p")],.indexed j (str "p")⟩
example : check false .longest (series 36) 0 = true := by kernel_rfl
example : check false .longest (series 36) 3 = true := by kernel_rfl
example : check false .longest (series 35) 1 = false := by kernel_rfl
example : check true .longest (proxy "k_") 3 = true := by kernel_rfl
example : check true .longest (proxy "k") 1 = false := by kernel_rfl
example : check true .longest (sparse 1) 1 = true := by kernel_rfl
example : check true .longest (sparse 1) 2 = true := by kernel_rfl
example : check true .longest (sparse 0) 1 = false := by kernel_rfl
example : check false .strict ⟨.empty,.missing,.absent⟩ 2 = false := by kernel_rfl

def reads (s : String) (r : Tokens → Option Tokens) : Bool :=
  match lexAll s with
  | .ok ts => (r ts).any List.isEmpty
  | _ => false
example : reads "var numbers={*[Symbol.iterator](){var i=0;while(true){yield 78+i++;}}};"
    (fun t => (Read.numbers t).map Prod.snd) = true := by kernel_rfl
example : reads "var numbers={*[Symbol.iterator](){var i=0;while(true){yield 78+i\n++;}}};"
    (fun t => (Read.numbers t).map Prod.snd) = false := by kernel_rfl
example : reads ",function(idx){return idx===2?'q':undefined;}"
    (fun t => (Read.closure t).map Prod.snd) = true := by kernel_rfl
example : reads ",function(){return idx===2?'q':undefined;}"
    (fun t => (Read.closure t).map Prod.snd) = false := by kernel_rfl
example : reads ",function(idx){return\nidx===2?'q':undefined;}"
    (fun t => (Read.closure t).map Prod.snd) = false := by kernel_rfl
example : reads "var padding={};for(var key in inputs){padding[key]='different';}"
    (fun t => (Read.fillObject t).map Prod.snd) = true := by kernel_rfl

def mixed : Inputs := [[str "a"],[],[str "b",str "c"]]
example : finalAnswer .strict mixed = .mismatch := rfl
example : answerRows .longest mixed = 2 ∧ answerRows .shortest mixed = 0 := ⟨rfl,rfl⟩
example : safe mixed = true := by kernel_rfl
example : ForInputs false .longest (series 36) mixed :=
  every_width (p := ⟨false,.longest,[series 36]⟩) (by kernel_rfl) (.head _) (safe_inputs (by kernel_rfl))

end JsProof.Test262.IteratorZipBasic.Checks

#print axioms JsProof.Objects.Iteration.Zip.Dense.close_no_value
#print axioms JsProof.Objects.Iteration.Zip.Dense.probe_no_value
#print axioms JsProof.Objects.Iteration.Zip.Dense.stop_first
#print axioms JsProof.Objects.Iteration.Zip.Dense.strict_failure
#print axioms JsProof.Objects.Iteration.Zip.Dense.store
#print axioms JsProof.Objects.Iteration.Zip.Dense.Stored.preserved
#print axioms JsProof.Objects.Iteration.Zip.Dense.Stored.size
#print axioms JsProof.Objects.Iteration.Zip.Dense.Stored.item
#print axioms JsProof.Objects.Iteration.Zip.Dense.Stored.item_step
#print axioms JsProof.Objects.Iteration.Zip.Dense.Stored.done_step
#print axioms JsProof.Objects.Iteration.Zip.Dense.present_iff
#print axioms JsProof.Objects.Iteration.Zip.Dense.any_iff
#print axioms JsProof.Objects.Iteration.Zip.Dense.all_iff
#print axioms JsProof.Objects.Iteration.Zip.Dense.min_le_max
#print axioms JsProof.Objects.Iteration.Zip.Dense.active_iff
#print axioms JsProof.Objects.Iteration.Zip.Dense.row_below
#print axioms JsProof.Objects.Iteration.Zip.Dense.padded_below
#print axioms JsProof.Objects.Iteration.Zip.Dense.at_end
#print axioms JsProof.Objects.Iteration.Zip.Dense.at_gap
#print axioms JsProof.Objects.Iteration.Zip.Dense.shortest_end
#print axioms JsProof.Objects.Iteration.Zip.Dense.strict_end
#print axioms JsProof.Objects.Iteration.Zip.Dense.item_lane
#print axioms JsProof.Objects.Iteration.Zip.Dense.pad_lane
#print axioms JsProof.Objects.Iteration.Zip.Dense.aligned
#print axioms JsProof.Objects.Iteration.Zip.Dense.row
#print axioms JsProof.Objects.Iteration.Zip.Dense.emits
#print axioms JsProof.Objects.Iteration.Zip.Dense.terminal
#print axioms JsProof.Objects.Iteration.Zip.Dense.position
#print axioms JsProof.Objects.Iteration.Zip.Dense.advanced
#print axioms JsProof.Objects.Iteration.Zip.Dense.completed
#print axioms JsProof.Objects.Iteration.Zip.Dense.remains_finished
#print axioms JsProof.Objects.Iteration.Zip.empty_pads
#print axioms JsProof.Objects.Iteration.Zip.same_padding_loop
#print axioms JsProof.Objects.Iteration.Zip.success_path
#print axioms JsProof.Objects.Iteration.Zip.same_padding
#print axioms JsProof.Objects.Iteration.Zip.same_keyed_padding
#print axioms JsProof.Objects.Iteration.Zip.Dense.probe_outcome
#print axioms JsProof.Objects.Iteration.Zip.Dense.scan_outcome
#print axioms JsProof.Test262.IteratorZipBasic.passBoth
#print axioms JsProof.Test262.IteratorZipBasic.probe_frame
#print axioms JsProof.Test262.IteratorZipBasic.frame
#print axioms JsProof.Test262.IteratorZipBasic.deliver
#print axioms JsProof.Test262.IteratorZipBasic.safe_inputs
#print axioms JsProof.Test262.IteratorZipBasic.count
#print axioms JsProof.Test262.IteratorZipBasic.all_safe
#print axioms JsProof.Test262.IteratorZipBasic.helper_input
#print axioms JsProof.Test262.IteratorZipBasic.layout
#print axioms JsProof.Test262.IteratorZipBasic.restored_length
#print axioms JsProof.Test262.IteratorZipBasic.packed_length
#print axioms JsProof.Test262.IteratorZipBasic.limits
#print axioms JsProof.Test262.IteratorZipBasic.observes
#print axioms JsProof.Test262.IteratorZipBasic.work_same
#print axioms JsProof.Test262.IteratorZipBasic.sample_keys
#print axioms JsProof.Test262.IteratorZipBasic.checked
#print axioms JsProof.Test262.IteratorZipBasic.exact_yield
#print axioms JsProof.Test262.IteratorZipBasic.text_ok
#print axioms JsProof.Test262.IteratorZipBasic.non_string
#print axioms JsProof.Test262.IteratorZipBasic.trip_node
#print axioms JsProof.Test262.IteratorZipBasic.probe_sequence
#print axioms JsProof.Test262.IteratorZipBasic.probes
#print axioms JsProof.Test262.IteratorZipBasic.covers
#print axioms JsProof.Test262.IteratorZipBasic.Batch.all
#print axioms JsProof.Test262.IteratorZipBasic.every_width
#print axioms JsProof.Test262.IteratorZipBasic.verified
#print axioms JsProof.Test262.IteratorZipBasic.batch_verified
#print axioms JsProof.Test262.IteratorZipBasic.original
#print axioms JsProof.Test262.IteratorZipBasic.width
#print axioms JsProof.Test262.IteratorZipBasic.actual_pads
#print axioms JsProof.Test262.IteratorZipBasic.plain_values
#print axioms JsProof.Test262.IteratorZipBasic.before
#print axioms JsProof.Test262.IteratorZipBasic.projection
#print axioms JsProof.Test262.IteratorZipBasic.array_write
#print axioms JsProof.Test262.IteratorZipBasic.array_restore
#print axioms JsProof.Test262.IteratorZipBasic.slot_at
#print axioms JsProof.Test262.IteratorZipBasic.valid
#print axioms JsProof.Test262.IteratorZipBasic.pair_valid
#print axioms JsProof.Test262.IteratorZipBasic.pair_checked
#print axioms JsProof.Test262.IteratorZipBasic.Layout.probed
