import FlowErrorPrototypeConstructor
import FlowErrorPrototypeEnumerate

/-!
Preserve the original helper restriction. A property helper may observe
the Boolean delete failure in both modes. The Script's explicit delete
converts that same failure into TypeError only in strict mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorPrototypeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Objects.Conversion (toStringKey valueOfKey)
open ErrorPrototype (V Store ctor protoId base instanceHeap modified prototype)
open ErrorRender (text noGetters tags)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {S : Type} {w u : Heap S} {i : ObjectId} {v : V} {b : Bool} {n : Nat}

open ErrorPrototype (lex parse approved h)
variable {p : ErrorPrototype.Program} {helper : Bool}

def Executed : ErrorPrototype.Program → Prop
  | .remove expected => ∀ strict, Deleted strict expected
  | .assign => Assigned
  | .own => Trace (descriptor ctor) h (.data (.object protoId) false false false) h
  | .loop count => Trace loop h count h
  | .parent => ∀ dispatch, Trace (parent dispatch) base (.normal true) base
  | .invoke => Trace attempt h .typeError h
  | .objectTag value =>
    ∀ dispatch, Trace (tag dispatch) base (text value) (ErrorPrototype.update base)
  | .ctor a b => ∀ dispatch, Trace (constructor dispatch) base (text a,text b) modified

theorem executed_iff : Executed p ↔ ErrorPrototype.Evidence p := by
  cases p with
  | remove => exact forall_congr' fun _ => deleted_iff
  | assign => exact assigned_iff
  | own => exact descriptor_iff
  | loop => exact loop_iff
  | parent => exact forall_congr' fun _ => parent_iff
  | invoke => exact ⟨fun _ => ErrorPrototype.no_call .error,fun _ => rejected⟩
  | objectTag => exact tag_iff
  | ctor => exact constructor_iff

def Observed (usesHelper : Bool) (q : ErrorPrototype.Program) := q.helper = usesHelper ∧ Executed q

theorem observed_iff : Observed helper p ↔ ErrorPrototype.Observed helper p :=
  and_congr Iff.rfl executed_iff

theorem approved_iff : approved helper p = true ↔ Observed helper p :=
  ErrorPrototype.approved_iff.trans observed_iff.symm

def Pass (helper : Bool) (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed helper p

theorem pass_iff {strict src} : Pass helper strict src ↔ ErrorPrototype.Pass helper strict src := by
  constructor
  · rintro ⟨_,_,input,parsed,path⟩; exact ⟨_,_,input,parsed,observed_iff.mp path⟩
  · rintro ⟨_,_,input,parsed,ran⟩; exact ⟨_,_,input,parsed,observed_iff.mpr ran⟩

theorem verified {raw header body : String} {ts p helper}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved helper p = true) (strict : Bool) : Pass helper strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {strict src} (ok : Pass helper strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved helper p = true :=
  ErrorPrototype.Pass.replay (pass_iff.mp ok)

theorem Pass.strict_delete {src} (ok : Pass true true src)
    (drop : ∀ ts, LexedWith lex true src ts → parse ts = some (.remove b)) :
    Trace (erase ctor) h (.normal false) h ∧ Trace (expression true ctor) h .typeError h := by
  obtain ⟨ts,_,spell,parsed,path⟩ := ok
  cases Option.some.inj (parsed.symm.trans (drop ts spell))
  exact ⟨(path.2 true).2.1,(path.2 true).2.2.1⟩

end JsProof.Test262.ErrorPrototypeComposition
