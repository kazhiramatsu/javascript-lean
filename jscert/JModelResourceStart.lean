import JModelResourceCommand
import FlowSeries

/-!
Instantiate the entire list of global declarations before resolving
the stack constructor. Allocation and placement see the actual global
object left by declaration instantiation. Only entry resets the realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Disposable
open Objects Test262 Test262.ResourceStack
open GeneratorMeta (V key flag)
open Flow (Runs)
open Flow.Linear (Code machine effect fetch require require_eq sequence lookup action)
variable {k : Family} {m t u : Machine} {i : ObjectId} {x : String} {op : Method}

open Flow.Linear (store store_iff store_read store_write store_require store_bind store_fetch)
open ResourcePromise (World)
variable {p : ResourceStack.Program} {xs : List String}

def introduce (x : String) : Code Machine Unit :=
  .read fun s => fetch (GlobalVar.introduce 2 s.heap (key x)) fun h =>
    .write {s with heap := h} (.done ())

theorem introduce_iff :
    Runs machine (introduce x) m () t ↔
      GlobalVar.introduce 2 m.heap (key x) = some t.heap ∧ t.nextSymbol = m.nextSymbol := by
  rw [store_iff,introduce,store_read,store_fetch]
  cases GlobalVar.introduce 2 m.heap (key x) with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | some h =>
    change some {m with heap := h} = some t ↔ _
    constructor
    · intro a; cases a; exact ⟨rfl,rfl⟩
    · rintro ⟨eq,same⟩
      cases t
      cases eq
      cases same
      rfl

theorem declarations :
    Runs machine (Flow.Series.compile introduce xs) m () t ↔
      declare xs m.heap = some t.heap ∧ t.nextSymbol = m.nextSymbol := by
  induction xs generalizing m with
  | nil =>
    rw [Flow.Series.empty,declare]
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    · rintro ⟨eq,same⟩
      cases m; cases t; cases eq; cases same; rfl
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨s,first,tail⟩
      obtain ⟨one,start⟩ := introduce_iff.mp first
      obtain ⟨more,stop⟩ := ih.mp tail
      exact ⟨Assign.bind_some_iff.mpr ⟨_,one,more⟩,stop.trans start⟩
    · rintro ⟨run,same⟩
      obtain ⟨h,one,more⟩ := Assign.bind_some_iff.mp run
      exact ⟨{m with heap := h},introduce_iff.mpr ⟨one,rfl⟩,ih.mpr ⟨more,same⟩⟩

def realm (k : Family) : Machine := {heap := initial k}

def construct (p : ResourceStack.Program) : Code Machine Unit :=
  .read fun s =>
    let k := p.family
    require (load k s.heap 2 k.name = some (.object 3)) <|
    require (load k s.heap 3 "prototype" = some (.object 4)) <|
    let (i,h) := Resources.create k 4 s.heap
    .write {s with heap := h} <|
      fetch (GlobalVar.place 2 h (key p.name) (.object i)) fun u => .write {s with heap := u} (.done ())

def entry (p : ResourceStack.Program) : Code Machine Unit :=
  .write (realm p.family) ((Flow.Series.compile introduce p.names).bind fun _ => construct p)

theorem entry_iff : Runs machine (entry p) m () t ↔ start p = some t := by
  rw [entry,Runs.write_iff,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,⟨h,n⟩,first,second⟩
    obtain ⟨ds,same⟩ := declarations.mp first
    change n = 2 at same
    subst n
    refine Assign.bind_some_iff.mpr ⟨h,ds,?_⟩
    rw [store_iff,construct,store_read,store_require] at second
    obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp second
    refine Assign.bind_some_iff.mpr ⟨(),a,?_⟩
    rw [store_require] at b
    obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
    refine Assign.bind_some_iff.mpr ⟨(),c,?_⟩
    rw [store_write,store_fetch] at d
    exact d
  · intro ok
    obtain ⟨h,ds,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
    refine ⟨(),{heap := h},declarations.mpr ⟨ds,rfl⟩,?_⟩
    rw [store_iff,construct,store_read,store_require]
    refine Assign.bind_some_iff.mpr ⟨(),a,?_⟩
    rw [store_require]
    refine Assign.bind_some_iff.mpr ⟨(),c,?_⟩
    rw [store_write,store_fetch]
    exact d

theorem initialized (strict : Bool) (run : Runs machine (entry p) m () t) :
    Started strict p t := started (entry_iff.mp run) strict

end JsProof.JSCert.Registered.Disposable
