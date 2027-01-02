import JFlowBigIntGate

/-!
Check a proposed input using only the compiled formula for the selected
function. The challenge starts at an exported function on the initial
heap. A missing row, an inadmissible argument or an unsupported diagnosis
cannot yield a refutation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.CallPolicy
open JsProof.Flow JsProof.Flow.Conditions
open Frames Integers CallArguments Assembly Obligations
variable {m ds : Module} {cs : Contracts} {fn : Flow.Decl} {i n : Nat}
  {c : Flow.Contract} {s : World} {r : Val} {input : InputsByName}
  {args extra : List Val} {need : Prop}

def disputed (cs : Contracts) (items : Collection m m) (i : Nat) (input : InputsByName)
    (issue : Issue) : Prop :=
  let h := (Module.initial m).heap
  match Module.functionAt m (i+1), contractAt cs (i+1) with
  | some d, some c =>
    d.exported = true ∧ c.name = d.name ∧
    match issue with
    | .precondition =>
      match Module.entryAt (rows cs h input items) i with
      | some (vs,condition) => c.pre h .undef vs ∧ ¬condition
      | none => False
    | .postcondition =>
      match Module.entryAt (predictions input items) i with
      | some (vs,out) => c.pre h .undef vs ∧ ¬c.post h .undef vs out h
      | none => False
    | .divergence => False
  | _, _ => False

theorem valid (keys : List String) (input : InputsByName) :
    admissible m (Module.initial m).heap .undef (Arguments.pack keys input) :=
  ⟨.inl rfl,trivial,Arguments.valid _⟩

theorem challenge {allow : Request → World → Bool} {issue : Issue}
    (ok : Assembly.accepts n m = true) (same : Agrees (guarded m cs) allow)
    (coverage : cs.map Flow.Contract.name = m.map Flow.Decl.name)
    (live : ∀ c ∈ cs, c.live m)
    (bad : disputed cs (collection ok) i input issue) :
    Counterexample m cs (i+1) issue := by
  unfold disputed at bad
  dsimp only at bad
  split at bad
  · rename_i d c found listed
    obtain ⟨exported,named,wrong⟩ := bad
    cases issue with
    | divergence => exact False.elim wrong
    | precondition =>
      dsimp only at wrong
      split at wrong
      · rename_i vs condition hit
        obtain ⟨_,_,_,rfl,_⟩ := locate hit
        apply denied_call (extra := []) (r := .undef) ok hit same coverage live found exported listed named
        · rw [List.append_nil]; exact valid _ _
        · rw [List.append_nil]; exact wrong.1
        · exact wrong.2
      · exact False.elim wrong
    | postcondition =>
      dsimp only at wrong
      split at wrong
      · rename_i vs out hit
        obtain ⟨_,_,_,_,rfl,_⟩ := predicted _ hit
        apply wrong_answer (extra := []) (r := .undef) (h := (Module.initial m).heap) ok hit
          coverage live found exported listed named
        · rw [List.append_nil]; exact valid _ _
        · rw [List.append_nil]; exact wrong.1
        · rw [List.append_nil]; exact wrong.2
      · exact False.elim wrong
  · exact False.elim bad

theorem Unary.dispute (us : List Unary) {issue : Issue}
    (ok : Assembly.accepts n m = true) (input : InputsByName) (i : Nat)
    (coverage : (Unary.contracts us).map Flow.Contract.name = m.map Flow.Decl.name)
    (bad : disputed (Unary.contracts us) (collection ok) i input issue) :
    Counterexample m (Unary.contracts us) (i+1) issue :=
  challenge ok (Gate.agrees m (us.map Unary.gate)) coverage (Unary.complete us) bad

end JsProof.JSCert.FlowBridge.CallPolicy
