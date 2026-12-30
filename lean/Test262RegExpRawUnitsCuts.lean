import Test262RegExpRawUnits

/-! Cut a list replay at arbitrary statement boundaries. Tickets are
untrusted hints. Each equality compares complete heaps and scopes,
including the invariant prefix and all new nodes and flag slots. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
namespace JsProof.Test262.RegExpRawUnits
open Objects
open StringFlags (Realm)

structure Ticket where
  nodes : List Objects.Object
  slots : List (ObjectId × Values.Text)
  deriving Lean.ToExpr

def Ticket.restore (x : Ticket) : Realm :=
  let h := initial.heap
  ⟨{h with nodes := h.nodes ++ x.nodes},{slots:=x.slots}⟩

def delta (r t : Realm) : Ticket :=
  ⟨t.heap.nodes.drop r.heap.nodes.length,
   t.scope.slots.take (t.scope.slots.length - r.scope.slots.length)⟩

def Ticket.extend (x y : Ticket) : Ticket :=
  ⟨x.nodes ++ y.nodes,y.slots ++ x.slots⟩

def part (x : Ticket) (ys : Program) := walk x.restore ys
def Ticket.result (x : Ticket) := some x.restore
def passed (x : Ticket) (ys : Program) := (part x ys).isSome

theorem append_walk (a b : Program) {r t : Realm} (first : walk r a = some t) :
    walk r (a ++ b) = walk t b := by
  induction a generalizing r with
  | nil => cases first;rfl
  | cons q qs ih =>
    obtain ⟨u,one,others⟩ := Assign.bind_some_iff.mp first
    rw [List.cons_append,walk,one]
    exact ih others

theorem merge (a b : Program) (x y : Ticket)
    (first : part x a = y.result) (rest : passed y b = true) :
    passed x (a ++ b) = true := by
  unfold passed part
  rw [append_walk a b (t := y.restore) first]
  exact rest

theorem end_ok (x : Ticket) : passed x [] = true := rfl

def root : Ticket := ⟨[],[]⟩

theorem begin_ok (p : Program) (ok : passed root p = true) : check p = true := ok

end JsProof.Test262.RegExpRawUnits
