import Test262SmSuperDispatchWorld

/-!
Object.setPrototypeOf updates only the constructor link. The class prototype object and its parent remain unchanged, as do the dispatch table and all class bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDispatch
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

def update (h : Store) (i : Nat) (proposal : Option Nat) : Option Store :=
  match Prototypes.set h i proposal with
  | some (.normal true,t) => some t
  | _ => none

structure Changed (h : Store) (i : Nat) (p : Option Nat) (t : Store) : Prop where
  internal : Prototypes.set h i p = some (.normal true,t)
  api : Prototypes.objectSet Proxies.inert h (.object i) (Prototypes.encode p) =
    some (.normal (.object i),t)
  rules : Prototypes.Modified h i p (.normal true,t)

theorem update_iff {h i p t} : update h i p = some t ↔ Changed h i p t := by
  constructor
  · intro ok
    have hit : Prototypes.set h i p = some (.normal true,t) := by
      unfold update at ok
      cases done : Prototypes.set h i p with
      | none => rw [done] at ok;cases ok
      | some out =>
        rw [done] at ok
        cases out with
        | mk c u =>
          cases c with
          | normal b => cases b <;> cases ok;rfl
          | _ => cases ok
    have yes := (Prototypes.ordinary h i p).trans hit
    exact ⟨hit,Prototypes.object_result yes,Prototypes.set_sound hit⟩
  · intro ok
    rw [update,ok.internal]

theorem Changed.current {h i p t} (step : Changed h i p t) :
    ∃ o, h.node i = some o ∧ t.node i = some {o with prototype:=p} := by
  cases step.rules with
  | same hit link =>
    cases link
    exact ⟨_,hit,hit⟩
  | change hit => exact ⟨_,hit,Prototypes.replace_hit hit p⟩

theorem Changed.other {h i p t} (step : Changed h i p t)
    {j : Nat} (different : j ≠ i) : t.node j = h.node j :=
  let ⟨_,hit,_⟩ := step.current
  (step.rules.frame hit).2.1 j different

theorem Changed.target {h i f t} (step : Changed h i (some f) t)
    (p : Plan) (active : p.active = i) {v} (cap : p.classify f = some v) :
    Resolves p ⟨t,none⟩ f v := by
  obtain ⟨_,_,now⟩ := step.current
  cases active
  exact ⟨_,now,rfl,cap⟩

def proposal (s : RealmState) : Option String → Option Nat
  | none => some sin
  | some name => s.base name

def reparent (s : RealmState) (name : String) (to : Option String) : Option RealmState := do
  let (i,_) ← s.derived name
  let f ← proposal s to
  let t ← update s.heap i (some f)
  pure {s with heap:=t,last:=.object i}

def Reparented (s : RealmState) (name : String) (to : Option String) (t : RealmState) :=
  ∃ i mode f h, s.derived name = some (i,mode) ∧ proposal s to = some f ∧
    Changed s.heap i (some f) h ∧ t = {s with heap:=h,last:=.object i}

theorem reparent_iff {s x y t} : reparent s x y = some t ↔ Reparented s x y t := by
  constructor
  · intro ok
    obtain ⟨⟨i,m⟩,read,a⟩ := unpack ok
    obtain ⟨f,n,b⟩ := unpack a
    obtain ⟨u,write,done⟩ := unpack b
    cases done
    exact ⟨i,m,f,u,read,n,update_iff.mp write,rfl⟩
  · rintro ⟨_,_,_,_,read,n,write,rfl⟩
    exact repack read (repack n (repack (update_iff.mpr write) rfl))

end JsProof.Test262.SmSuperDispatch
