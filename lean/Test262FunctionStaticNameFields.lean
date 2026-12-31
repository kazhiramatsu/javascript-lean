import Test262FunctionStaticNameBuild

/-! Only a literal-return getter of the class under test may be called. Its original constructor receiver and empty argument list are checked. Descriptor reads take a different path. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionStaticName
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (infoName)

open FunctionMetadata (Channel)
open FunctionSurface (str)

def invoke (d : Definition) : Calls Unit := fun i receiver args h =>
  match d.behavior with
  | .getter result =>
    if i = fn ∧ receiver = .object ctor ∧ args = [] then (.normal (.primitive (.text result)),h)
    else (.typeError,h)
  | _ => (.typeError,h)

theorem invoked {d i r xs h v t} (ok : invoke d i r xs h = (.normal v,t)) :
    ∃ s, d.behavior = .getter s ∧ i = fn ∧ r = .object ctor ∧ xs = [] ∧
      v = .primitive (.text s) ∧ t = h := by
  unfold invoke at ok
  cases b : d.behavior with
  | getter s =>
    simp only [b] at ok
    split at ok
    · rename_i p
      cases ok
      exact ⟨s,rfl,p.1,p.2.1,p.2.2,rfl,rfl⟩
    · cases ok
  | _ => rw [b] at ok; cases ok

def fetch (d : Definition) (h : Store) : Channel → Option V
  | .direct => do
    let (.normal x,_) ← get (invoke d) h ctor infoName (.object ctor) 1 | none
    return x
  | .getter => FunctionMetadata.via h ctor infoName .getter
  | .setter => FunctionMetadata.via h ctor infoName .setter

theorem unchanged {d h i k self fuel v t}
    (ok : Get (invoke d) h i k self fuel (.normal v,t)) : t = h := by
  obtain ⟨hit,_,used⟩ := ok
  have act := read_iff.mp used
  generalize hit.map Found.descriptor = desc at act
  cases desc with
  | none => cases act;rfl
  | some desc =>
    cases desc with
    | data => cases act;rfl
    | accessor getter _ _ _ =>
      cases getter with
      | none => cases act;rfl
      | some i =>
        obtain ⟨_,_,_,_,_,_,eq⟩ := invoked (i:=i) (xs:=[]) (d:=d) (h:=h) (r:=self) act
        exact eq

def Fetched (d : Definition) (h : Store) (ch : Channel) (v : V) : Prop :=
  match ch with
  | .direct => Get (invoke d) h ctor infoName (.object ctor) 1 (.normal v,h)
  | _ => FunctionMetadata.Via h ctor infoName ch v

theorem fetched {d h ch v} (ok : fetch d h ch = some v) : Fetched d h ch v := by
  cases ch with
  | direct =>
    obtain ⟨⟨c,m⟩,got,r⟩ := Assign.bind_some_iff.mp ok
    cases c <;> cases r
    have term := get_iff.mpr got
    have eq := unchanged term
    cases eq
    exact term
  | getter => exact FunctionMetadata.accessed (ch:=.getter) ok
  | setter => exact FunctionMetadata.accessed (ch:=.setter) ok

def typeOf : V → Option V
  | .object i => if i = fn then some (str "function") else none
  | .primitive (.text _) => some (str "string")
  | .primitive .undef => some (str "undefined")
  | _ => none

theorem function_type {v} (ok : typeOf v = some (str "function")) : v = .object fn := by
  cases v with
  | object i =>
    simp only [typeOf] at ok
    split at ok
    · rename_i e;cases e;rfl
    · cases ok
  | primitive p => cases p <;> cases ok
  | symbol _ => cases ok

end JsProof.Test262.FunctionStaticName
