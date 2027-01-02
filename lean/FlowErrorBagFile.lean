import FlowErrorBagPrepare

/-!
Read the projection from the post-commit heap. The independent receiver
inspection refers to the source immediately before collection. Its
result must agree with the one actual event recorded in the getter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorReceiverBagComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ErrorReceiverBag (Memory V Events key handler instanceOps origin initial)
open ErrorTextComposition (Operation)
open Objects (Heap ObjectId Key)
open Values (Text)
variable {h t : Memory} {i j : ObjectId} {v : V} {k : Key} {s : Text}
  {p : ErrorReceiverBag.Program}

open ErrorReceiverBag (start projected)

def Verified (p : ErrorReceiverBag.Program) :=
  ∃ z h t o, Created p.message ∧ Trace setup (start p) () z ∧
    Trace (getter p.k) z (.normal (.object 17)) h ∧
    Trace (inspect (.object 17)) h (.normal p.expected) h ∧
    Trace copy h (.normal (.object 18)) t ∧
    t.extra = [(.object 17,p.expected)] ∧ t.node 18 = some o ∧ projected p o = true

theorem verified_iff : Verified p ↔ ErrorReceiverBag.Verified p :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr created_iff (and_congr setup_iff (and_congr getter_iff
      (and_congr inspect_iff (and_congr copy_iff Iff.rfl))))

theorem check_iff : ErrorReceiverBag.check p = true ↔ Verified p := by
  refine ⟨fun ok => verified_iff.mpr (ErrorReceiverBag.verified ok),?_⟩
  intro path
  obtain ⟨z,h,t,o,_,setupRun,getterRun,test,define,events,node,props⟩ := verified_iff.mp path
  rw [ErrorReceiverBag.check,decide_eq_true_eq,ErrorReceiverBag.observe,
    ErrorReceiverBag.setup_iff.mpr setupRun]
  dsimp only [Bind.bind,Option.bind]
  rw [getterRun]
  dsimp only [Bind.bind,Option.bind,guard]
  rw [Objects.Properties.defineProperties_iff.mpr define]
  dsimp only [Bind.bind,Option.bind]
  rw [node]
  dsimp only [Bind.bind,Option.bind]
  have received : ErrorReceiverBag.inspect h (.object 17) = some (.normal p.expected,h) :=
    Objects.HasInstance.run_iff.mpr test
  rw [decide_eq_true received,decide_eq_true events,props]; rfl

open ErrorReceiverBag (lexAll parse check)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass_iff {strict src} : Pass strict src ↔ ErrorReceiverBag.Pass strict src := by
  constructor
  · rintro ⟨_,_,input,parsed,path⟩; exact ⟨_,_,input,parsed,verified_iff.mp path⟩
  · rintro ⟨_,_,input,parsed,ran⟩; exact ⟨_,_,input,parsed,verified_iff.mpr ran⟩

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : ErrorReceiverBag.Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,
    verified_iff.mpr (ErrorReceiverBag.verified accepted)⟩

theorem Pass.replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨_,_,spell,parsed,seen⟩ := ok
  exact ⟨_,_,spell,parsed,check_iff.mpr seen⟩

end JsProof.Test262.ErrorReceiverBagComposition
