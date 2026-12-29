import Test262ProxyKeyOrderBuild

/-! Missing reports have to pass the Proxy invariants for every
key. This branch of ObjectDefineProperties never gets a value or
converts it to a descriptor. Object.getOwnPropertyDescriptors creates
its result only after obtaining the keys. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ProxyKeyOrder
open Objects
open IntegrityHandler (plain proxy)

def absent (m : Trap) : World → List Key → Option World
  | h,[] => some h
  | h,k :: ks => do
    let (.normal none,t) ← (ops m).own h proxy k | none
    absent m t ks

inductive Misses (m : Trap) : World → List Key → World → Prop where
  | finish : Misses m h [] h
  | step : (ops m).own h proxy k = some (.normal none,t) →
      Misses m t ks u → Misses m h (k::ks) u

theorem absent_iff {h t : World} {m : Trap} {ks : List Key} :
    absent m h ks = some t ↔ Misses m h ks t := by
  induction ks generalizing h with
  | nil =>
    constructor
    · intro ok; cases ok; exact .finish
    · intro ok; cases ok; rfl
  | cons k ks ih =>
    constructor
    · intro ok
      obtain ⟨⟨out,u⟩,eq,more⟩ := Assign.bind_some_iff.mp ok
      cases out with
      | normal d =>
        cases d with
        | none => exact .step eq (ih.mp more)
        | some => cases more
      | _ => cases more
    · intro ok
      cases ok with
      | step eq more => exact Assign.bind_some_iff.mpr ⟨_,eq,ih.mpr more⟩

inductive Collection where
  | define | describe
  deriving Lean.ToExpr, Repr

def gather (m : Trap) (h : World) : Collection → Option World
  | .define => do
    let (_,t) := h.allocate plain
    let (.normal ks,u) ← (ops m).keys t proxy | none
    absent m u ks
  | .describe => do
    let (.normal ks,u) ← (ops m).keys h proxy | none
    absent m (u.allocate plain).2 ks

inductive Gathered (m : Trap) (h : World) : Collection → World → Prop where
  | define :
    h.allocate plain = (i,t) →
    (ops m).keys t proxy = some (.normal ks,u) →
    Misses m u ks final →
    Objects.Properties.Writes i final [] (.normal (.object i),final) →
    Gathered m h .define final
  | describe :
    (ops m).keys h proxy = some (.normal ks,u) →
    u.allocate plain = (i,t) →
    Misses m t ks final →
    Gathered m h .describe final

theorem gathered {m : Trap} {h t : World} {c : Collection} (ok : gather m h c = some t) :
    Gathered m h c t := by
  cases c with
  | define =>
    obtain ⟨⟨out,u⟩,keys,more⟩ := Assign.bind_some_iff.mp ok
    cases out with
    | normal ks => exact .define rfl keys (absent_iff.mp more) .finish
    | _ => cases more
  | describe =>
    obtain ⟨⟨out,u⟩,keys,more⟩ := Assign.bind_some_iff.mp ok
    cases out with
    | normal ks => exact .describe keys rfl (absent_iff.mp more)
    | _ => cases more

end JsProof.Test262.ProxyKeyOrder
