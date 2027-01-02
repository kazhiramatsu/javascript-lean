import JModelStmtEvalCall

/-!
Instantiate the globals in the calling realm. Evaluate the initializer
in its own environment, write the caller bindings in source order,
and restore the caller local list. Keep the heap and returned closure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.PairEval
open Test262 Test262.StatementPairEval
open GeneratorMeta (V num key str unpack repack)
open StatementPair (Frame Place)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching require require_iff)
variable {s t u w : StatementPair.Frame} {p : StatementPairEval.Program}
  {v : V} {strict : Bool} {src input : String} {text : Values.Text}
  {extra : Option Nat} {out : StatementPairEval.Outcome}

def start : StatementPair.Frame := ⟨StatementPairEval.heap,⟨StatementPairEval.root,[]⟩,none⟩

def install (strict : Bool) (extra : Option Nat) : Code StatementPair.Frame Unit :=
  .read fun h =>
    fetch (h.env.declare (.script strict) (key "result") .variable) fun first =>
    fetch (match extra with
      | none => some first
      | some _ => first.declare (.script strict) (key "expected") .variable) fun env =>
    require (VariableGlobal.value env.target (.name "eval") = some (.object 7)) <|
      .write {h with env} (.done ())

theorem installed : Runs machine (install strict extra) start () s ↔
    StatementPairEval.reserve strict extra = some s := by
  rw [install,Runs.read_iff,fetching,StatementPairEval.reserve]
  constructor
  · rintro ⟨_,a,next⟩
    obtain ⟨_,b,more⟩ := fetching.mp next
    obtain ⟨c,done⟩ := require_iff.mp more
    obtain ⟨_,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp done)
    cases extra <;> exact repack a (repack b (repack (AnnexProperty.permit c) rfl))
  · intro ok
    obtain ⟨_,a,ok⟩ := unpack ok
    cases extra <;>
      obtain ⟨_,b,ok⟩ := unpack ok <;>
      obtain ⟨_,c,done⟩ := unpack ok <;>
      cases done <;>
      exact ⟨_,a,fetching.mpr ⟨_,b,require_iff.mpr ⟨AnnexProperty.allowed c,.write .done⟩⟩⟩

def restore (extra : Option Nat) (v : V) : Code StatementPair.Frame Unit :=
  .read fun h =>
    fetch (StatementPairEval.write h.env.target "result" v) fun first =>
    .write {h with env := ⟨first,[]⟩} <| .read fun u =>
    fetch (writeExpected u.env.target extra) fun last =>
    .write {u with env := ⟨last,[]⟩} (.done ())

theorem restored : Runs machine (restore extra v) s () t ↔
    StatementPairEval.commit s v extra = some t := by
  rw [restore,Runs.read_iff,fetching,StatementPairEval.commit]
  constructor
  · rintro ⟨_,first,next⟩
    obtain ⟨_,last,done⟩ := fetching.mp (Runs.read_iff.mp (Runs.write_iff.mp next))
    obtain ⟨_,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp done)
    exact repack first (repack last rfl)
  · intro ok
    obtain ⟨_,first,next⟩ := unpack ok
    obtain ⟨_,last,done⟩ := unpack next
    cases done
    exact ⟨_,first,.write (.read (fetching.mpr ⟨_,last,.write .done⟩))⟩

end JsProof.JSCert.Registered.PairEval
