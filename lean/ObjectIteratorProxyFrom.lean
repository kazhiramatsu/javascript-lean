import ObjectIteratorWrapper

/-! Iterator.from on object inputs. The two property reads and
OrdinaryHasInstance are explicit operations so a proxy may observe
their order, call a method with a replacement receiver and mutate
the heap before an eventual wrapper allocation. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Iteration.ProxyFrom
open From (Config Handle wrap afterReturn)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Helper (Request)
variable {S : Type}

structure Access (S : Type) where
  read : Heap S → ObjectId → Key → Option (Outcome S Value)
  inherits : Heap S → ObjectId → ObjectId → Option (Bool × Heap S)

def ordinary (ops : Hooks S) : Access S where
  read := fun h i k => get ops.call h i k (.object i) h.nodes.length
  inherits := fun h i p => (Lineage.contains h i p).map (fun seen => (seen,h))

def obtainRecord (a : Access S) (ops : Hooks S) (cfg : Config) (h : Heap S) (i : ObjectId) :
    Option (Outcome S Record) := do
  let got ← a.read h i (.symbol cfg.symbol)
  (openMethod ops i got).bind fun j t => do
    let next ← a.read t j nextKey
    return next.map (fun fn => ⟨j,fn⟩)

def expose (a : Access S) (cfg : Config) (h : Heap S) (r : Record) :
    Option (Outcome S Handle) := do
  let (seen,t) ← a.inherits h r.iterator cfg.iterProto
  if seen then return (.normal ⟨r.iterator,none⟩,t)
  let (wrapper,u) := wrap cfg t r
  return (.normal wrapper,u)

def run (a : Access S) (ops : Hooks S) (cfg : Config) (h : Heap S) (i : ObjectId) :
    Option (Outcome S Handle) := do
  let got ← obtainRecord a ops cfg h i
  got.bind fun r t => expose a cfg t r

def Wrapped (a : Access S) (ops : Hooks S) (cfg : Config)
    (h : Heap S) (i : ObjectId) (w : Handle) (u : Heap S) :=
  ∃ got j t fn z q,
    a.read h i (.symbol cfg.symbol) = some got ∧ openMethod ops i got = (.normal j,t) ∧
    a.read t j nextKey = some (.normal fn,z) ∧
    a.inherits z j cfg.iterProto = some (false,q) ∧ wrap cfg q ⟨j,fn⟩ = (w,u)

def request (a : Access S) (ops : Hooks S) (root : ObjectId) (h : Heap S) :
    Option Record → Request → Option (Outcome S Value)
  | some r,.leave => do
    let got ← a.read h r.iterator returnKey
    return afterReturn ops root r.iterator got
  | slot,op => From.apply ops root h slot op

variable {a : Access S} {ops : Hooks S} {cfg : Config} {h u : Heap S} {i : ObjectId}
  {r : Record} {w : Handle} {root : ObjectId}

theorem wrap_iff (branded : w.slot.isSome = true) :
    run a ops cfg h i = some (.normal w,u) ↔ Wrapped a ops cfg h i w u := by
  constructor
  · intro ok
    obtain ⟨⟨tag,z⟩,opened,rest⟩ := Assign.bind_some_iff.mp ok
    cases tag with
    | normal r =>
      change expose a cfg z r = some (.normal w,u) at rest
      obtain ⟨⟨seen,q⟩,inherit,eq⟩ := Assign.bind_some_iff.mp rest
      cases seen with
      | true => cases eq; cases branded
      | false =>
        cases eq
        obtain ⟨got,read,rest⟩ := Assign.bind_some_iff.mp opened
        cases first : openMethod ops i got with
        | mk status t =>
          rw [first] at rest
          cases status with
          | normal j =>
            obtain ⟨⟨e,v⟩,method,tail⟩ := Assign.bind_some_iff.mp rest
            cases e with
            | normal fn =>
              cases tail
              exact ⟨got,j,t,fn,v,q,read,first,method,inherit,rfl⟩
            | _ => cases tail
          | _ => cases rest
    | _ => cases rest
  · rintro ⟨got,j,t,fn,v,q,read,called,method,inherit,wrapped⟩
    refine Assign.bind_some_iff.mpr ⟨(.normal ⟨j,fn⟩,v),?_,?_⟩
    · refine Assign.bind_some_iff.mpr ⟨got,read,?_⟩
      rw [called]
      exact Assign.bind_some_iff.mpr ⟨_,method,rfl⟩
    · change expose a cfg v ⟨j,fn⟩ = _
      refine Assign.bind_some_iff.mpr ⟨_,inherit,?_⟩
      change some (Objects.Completion.normal (wrap cfg q ⟨j,fn⟩).1,(wrap cfg q ⟨j,fn⟩).2) = _
      rw [wrapped]

theorem ordinary_expose :
    expose (ordinary ops) cfg h r = From.expose cfg h r := by
  dsimp only [expose,ordinary,From.expose]
  cases Lineage.contains h r.iterator cfg.iterProto with
  | some seen => cases seen <;> rfl
  | none => rfl

theorem ordinary_run : run (ordinary ops) ops cfg h i = From.run ops cfg h (.object i) := by
  rw [run,From.run]
  change (From.obtainRecord ops cfg h (.object i)).bind _ = _
  cases From.obtainRecord ops cfg h (.object i) with
  | none => rfl
  | some p =>
    obtain ⟨tag,t⟩ := p
    cases tag with
    | normal => exact ordinary_expose
    | _ => rfl

theorem ordinary_request (slot : Option Record) (op : Request) :
    request (ordinary ops) ops root h slot op = From.apply ops root h slot op := by
  cases slot <;> cases op <;> rfl

theorem next_captured : request a ops root h (some r) .next =
    some (Keyed.Constructor.call ops h r.iterator [] r.method) := rfl

theorem return_fresh {out} : request a ops root h (some r) .leave = some out ↔
    ∃ got, a.read h r.iterator returnKey = some got ∧ afterReturn ops root r.iterator got = out := by
  constructor
  · intro ok
    obtain ⟨got,read,eq⟩ := Assign.bind_some_iff.mp ok
    exact ⟨got,read,Option.some.inj eq⟩
  · rintro ⟨got,read,rfl⟩
    exact Assign.bind_some_iff.mpr ⟨got,read,rfl⟩

end JsProof.Objects.Iteration.ProxyFrom
