import Test262IntlTagOrigin
import ObjectDefineOwn
import ObjectDelete

/-!
Treat an explicit value-only defineProperty, deletion and a subsequent lookup as separate operations. Failed deletion is never accepted, even if a sloppy-mode expression discards its result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTag
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlConstruction (selected Selected bound tagKey symbolCtor global access read reads)

def replacement (v : Text) : Objects.Properties.Fields := {value:=some (.primitive (.text v))}

def expected : Option Text → V
  | none => .undef
  | some x => .primitive (.text x)

def effect (x : Holder) (h : Store) : Action → Option Store
  | .change label => do
    let o ← h.node x.id
    let t ← Objects.Properties.define o tagKey (replacement label)
    return h.setNode x.id t
  | .remove _ => do
    let (.normal true,t) ← Deletion.remove h x.id tagKey | none
    return t
  | .lookup v => do
    guard (read h x.id tagKey (expected v))
    return h
  | .display src label => render x h src label

inductive Effect (x : Holder) (h : Store) : Action → Store → Prop where
  | change : h.node x.id = some o → Objects.Properties.Applied o tagKey (replacement label) t →
      Effect x h (.change label) (h.setNode x.id t)
  | remove : Deletion.Removed h x.id tagKey (.normal true,t) →
      (∀ strict, Deletion.enforce strict (.normal true,t) = (.normal true,t)) →
      Effect x h (.remove asserted) t
  | lookup : access h x.id tagKey (expected v) → Effect x h (.lookup v) h
  | display : Shown x h src label t → Effect x h (.display src label) t

theorem executed {x : Holder} {h a t} (active : Selected x.family h)
    (ok : effect x h a = some t) : Effect x h a t := by
  cases a with
  | change label =>
    obtain ⟨_,node,ok⟩ := unpack ok
    obtain ⟨_,applied,ok⟩ := unpack ok
    cases ok
    exact .change node (Objects.Properties.define_iff.mp applied)
  | remove forced =>
    obtain ⟨⟨b,u⟩,remove,ok⟩ := unpack ok
    cases b with
    | typeError | throwValue => cases ok
    | normal v =>
      cases v with
      | false => cases ok
      | true => cases ok;exact .remove (Deletion.remove_iff.mp remove) (fun _ => rfl)
  | lookup value =>
    obtain ⟨_,seen,ok⟩ := unpack ok
    cases ok
    exact .lookup (reads (guarded seen))
  | display => exact .display (shown active ok)

structure Resolved (x : Holder) (h : Store) : Prop where
  target : Selected x.family h
  name : access h global (key "Symbol") (.object symbolCtor)
  symbol : access h symbolCtor (key "toStringTag") (.symbol 0)

def run (x : Holder) (h : Store) : List Action → Option Store
  | [] => some h
  | a::rest => do
    guard (bound x.family h && keyVisible h)
    run x (← effect x h a) rest

inductive Runs (x : Holder) : Store → List Action → Store → Prop where
  | done : Runs x h [] h
  | more : Resolved x h → Effect x h a u → Runs x u rest t → Runs x h (a::rest) t

theorem runs {x h actions t} (ok : run x h actions = some t) : Runs x h actions t := by
  induction actions generalizing h with
  | nil => cases ok;exact .done
  | cons a rest ih =>
    obtain ⟨_,live,ok⟩ := unpack ok
    obtain ⟨_,one,rest⟩ := unpack ok
    have names := guarded live
    rw [Bool.and_eq_true,keyVisible,Bool.and_eq_true] at names
    have active := selected names.1
    exact .more ⟨active,reads names.2.1,reads names.2.2⟩ (executed active one) (ih rest)

def verify (p : Program) := (run p.owner p.owner.initial p.steps).isSome
def Passed (p : Program) := ∃ t, Runs p.owner p.owner.initial p.steps t

theorem verified {p} (ok : verify p = true) : Passed p := by
  cases success : run p.owner p.owner.initial p.steps with
  | none => rw [verify,success] at ok; cases ok
  | some t => exact ⟨t,runs success⟩

end JsProof.Test262.IntlTag
