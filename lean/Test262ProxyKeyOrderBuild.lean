import Test262ProxyKeyOrderTraps

/-! A sequence of ordinary assignments and an optional preparatory
seal or freeze. The handler identities are reserved in advance. Target
initialization never accesses those identities. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ProxyKeyOrder
open Objects
open IntegrityHandler (target)

abbrev Entry := Key × Nat

def initial (m : Trap) : World :=
  ⟨IntegrityHandler.nodes m.method IntegrityHandler.plain,[]⟩

def inert : Calls State := fun _ _ _ h => (.typeError,h)

def numeric (n : Nat) : Objects.Value := .primitive (.number (.ofNat n))

def put (h : World) (x : Entry) : Option World := do
  let (.normal true,t) ← Objects.set inert h target x.1 (numeric x.2) (.object target) 2 | none
  return t

def fill : World → List Entry → Option World
  | h,[] => some h
  | h,x :: xs => (put h x).bind fun t => fill t xs

inductive Initialized : World → List Entry → World → Prop where
  | done : Initialized h [] h
  | write : Objects.Set inert h target k (numeric n) (.object target) 2 (.normal true,t) →
    Initialized t xs u → Initialized h ((k,n)::xs) u

theorem put_iff {h t : World} {k : Key} {n : Nat} : put h (k,n) = some t ↔
    Objects.Set inert h target k (numeric n) (.object target) 2 (.normal true,t) := by
  constructor
  · intro ok
    obtain ⟨⟨result,u⟩,eq,ok⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal b =>
      cases b with
      | true => cases ok; exact set_iff.mpr eq
      | false => cases ok
    | _ => cases ok
  · intro ok
    exact Assign.bind_some_iff.mpr ⟨(.normal true,t),set_iff.mp ok,rfl⟩

theorem fill_iff {h t : World} {xs : List Entry} : fill h xs = some t ↔ Initialized h xs t := by
  induction xs generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done
    · intro ok;cases ok;rfl
  | cons x xs ih =>
    obtain ⟨k,n⟩ := x
    rw [fill,Assign.bind_some_iff]
    constructor
    · rintro ⟨u,ok,more⟩
      exact .write (put_iff.mp ok) (ih.mp more)
    · intro ok
      cases ok with
      | write first rest => exact ⟨_,put_iff.mpr first,ih.mpr rest⟩

def prepare (h : World) : Option Integrity.Level → Option World
  | none => some h
  | some level => do
    let (.normal true,t) ← Integrity.run Integrity.ordinary h target (.set level) | none
    return t

def Prepared (h : World) (t : World) : Option Integrity.Level → Prop
  | none => h = t
  | some level => Integrity.Runs Integrity.ordinary h target (.set level) (.normal true,t)

theorem prepare_iff {h t : World} {level : Option Integrity.Level} :
    prepare h level = some t ↔ Prepared h t level := by
  cases level with
  | none => exact ⟨fun eq => Option.some.inj eq,fun eq => congrArg some eq⟩
  | some level =>
    constructor
    · intro ok
      obtain ⟨⟨result,u⟩,eq,ok⟩ := Assign.bind_some_iff.mp ok
      cases result with
      | normal b =>
        cases b with
        | true => cases ok; exact Integrity.run_iff.mp eq
        | false => cases ok
      | _ => cases ok
    · intro ok
      exact Assign.bind_some_iff.mpr ⟨(.normal true,t),Integrity.run_iff.mpr ok,rfl⟩

end JsProof.Test262.ProxyKeyOrder
