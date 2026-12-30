import Test262PromiseDictionaryElementsCapture

/-!
The two verifyProperty calls are destructive. Inspect the parent, own prototype, constructibility and extensibility on the resulting heap. Selecting isConstructor changes only the active harness helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryElements
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
open GeneratorMeta (World)
open PromiseCallable (finish requested agrees Finished finish_iff)

def checkShape (h : World) (id : ObjectId) (p : Probe) : Bool :=
  agrees h id .parent && agrees {h with helpers:=.ctor} id (.nonConstructor p.ownPrototype (some p.isCtor)) &&
    agrees h id .extensible

def inspect (p : Probe) (h : World) (name : String) : Option World := do
  let .object id ← h.read name | none
  let u ← finish h id (requested p.length)
  let t ← finish u id (requested p.name)
  guard (checkShape t id p)
  return t

def Inspected (p : Probe) (h : World) (name : String) (t : World) : Prop :=
  ∃ id u, h.read name = some (.object id) ∧ Finished h id u (requested p.length) ∧
    Finished u id t (requested p.name) ∧ checkShape t id p = true

theorem inspected {p : Probe} {h t : World} {name : String} (ok : inspect p h name = some t) :
    Inspected p h name t := by
  unfold inspect at ok
  obtain ⟨v,got,ok⟩ := Async.bind_some ok
  cases v with
  | object i =>
    obtain ⟨u,l,ok⟩ := Async.bind_some ok
    obtain ⟨m,n,ok⟩ := Async.bind_some ok
    obtain ⟨_,valid,ok⟩ := Async.bind_some ok
    cases ok
    exact ⟨i,u,got,(finish_iff _ _ _ _).mp l,(finish_iff _ _ _ _).mp n,guarded valid⟩
  | _ => cases ok

def observe (p : Program) (h : World) : Option World := do
  let h ← inspect p.shape h "firstOnFulfilled"
  match p.op with
  | .all => return h
  | .settled => inspect p.shape h "firstOnRejected"

def distinct (h : World) (a : String × String) : Bool :=
  match h.read a.1,h.read a.2 with
  | some (.object x),some (.object y) => !(x == y)
  | _,_ => false

def verify (p : Program) : Bool :=
  (invoke p.op).any fun h => (observe p h).any fun t => p.different.all (distinct t)

def Passed (p : Program) : Prop :=
  ∃ h u t, invoke p.op = some h ∧ Inspected p.shape h "firstOnFulfilled" u ∧
    (match p.op with
      | .all => t = u
      | .settled => Inspected p.shape u "firstOnRejected" t) ∧
    (∀ a ∈ p.different, distinct t a = true) ∧
    ∃ w, PromiseDictionaryLedger.Played p.op (PromiseDictionaryLedger.begin (initial p.op).heap)
      inputs [.silent,.silent,.silent] w ∧ w.scanning = false ∧ w.remaining = 2 ∧
      w.keys = input.ownKeys

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  unfold verify at ok
  cases acquired : invoke p.op with
  | none => rw [acquired] at ok; cases ok
  | some h =>
    rw [acquired,Option.any_some] at ok
    cases result : observe p h with
    | none => rw [result] at ok; cases ok
    | some t =>
      rw [result,Option.any_some] at ok
      unfold observe at result
      obtain ⟨u,shape,result⟩ := Async.bind_some result
      refine ⟨h,u,t,acquired,inspected shape,?_,(Values.checked_all _ _).mp ok,awaiting p.op⟩
      cases op : p.op with
      | all => rw [op] at result; exact (Option.some.inj result).symm
      | settled => rw [op] at result; exact inspected result
end JsProof.Test262.PromiseDictionaryElements
