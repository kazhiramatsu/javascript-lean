import Test262IteratorMethodChainSource

/-! The inner call completes before outer helper construction.
Preserve the heap and both cursors even when the first result is
discarded. The second request may carry an arbitrary argument. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorMethodChain
open Objects
open IteratorTrace (Memory Cell)
open IteratorPlan (Apply)
open IteratorRows (start Started started)
open IteratorRows.Grid (Actions Relation)
open IteratorGuest (hooks)
open IteratorConsumer (resume Resumed resumed)
open Assignment.Closing (Hooks)

def observe (p : Program) (ops : Hooks Cell) (h : Memory) (k : ObjectId) : Option Memory := do
  let (.normal (.object _),t) ← resume ops h k .next [] | none
  let out ← resume ops t k .next [.primitive p.supplied]
  guard (IteratorLive.expect (.fields p.expected) out)
  return out.2

def Observed (p : Program) (ops : Hooks Cell) (h : Memory) (k : ObjectId) (v : Memory) :=
  ∃ j t x, Resumed ops h k .next (.normal (.object j),t) ∧
    (∀ args, resume ops t k .next args = some (x,v)) ∧
    Resumed ops t k .next (x,v) ∧ IteratorLive.Expected (.fields p.expected) (x,v)

theorem observed {p ops h k v} (ok : observe p ops h k = some v) : Observed p ops h k v := by
  obtain ⟨⟨tag,t⟩,first,more⟩ := Assign.bind_some_iff.mp ok
  cases tag with
  | normal o =>
    cases o with
    | object j =>
      obtain ⟨⟨x,u⟩,second,more⟩ := Assign.bind_some_iff.mp more
      obtain ⟨_,expected,eq⟩ := Assign.bind_some_iff.mp more
      cases eq
      exact ⟨j,t,x,resumed first,fun _ => second,resumed second,
        IteratorLive.expected (GeneratorMeta.guarded expected)⟩
    | _ => cases more
  | _ => cases more

def trial (p : Program) : Actions := fun cls a b h => do
  let (i,t) ← IteratorLazy.create h cls none
  let (inner,j,u) ← start (base p i) t i b
  let ops := outer (hooks (base p i) inner) j
  let (last,k,v) ← start ops u j a
  observe p (hooks ops last) v k

def Tried (p : Program) : Relation := fun cls a b h out =>
  ∃ i t inner j u last k v, IteratorLazy.Created h cls none i t ∧
    Started (base p i) t i b inner j u ∧
    Started (outer (hooks (base p i) inner) j) u j a last k v ∧
    Observed p (hooks (outer (hooks (base p i) inner) j) last) v k out

theorem tried {p cls a b h out} (ok : trial p cls a b h = some out) :
    Tried p cls a b h out := by
  obtain ⟨⟨i,t⟩,source,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨inner,j,u⟩,first,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨last,k,v⟩,second,seen⟩ := Assign.bind_some_iff.mp more
  exact ⟨i,t,inner,j,u,last,k,v,IteratorLazy.created source,started first,
    started second,observed seen⟩

def origin := IteratorRows.initial
def check (p : Program) := (IteratorRows.Grid.execute origin p.methods (trial p)).isSome
def Verified (p : Program) := IteratorRows.Grid.Verified origin p.methods (Tried p)
def propose (p : Program) := IteratorRows.Grid.propose origin p.methods (trial p)

theorem verified {p} (ok : check p = true) : Verified p :=
  IteratorRows.Grid.verified (actions := trial p) (R := Tried p) tried ok

end JsProof.Test262.IteratorMethodChain
