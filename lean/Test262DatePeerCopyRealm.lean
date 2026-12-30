import ObjectDateFreshCopy
import Test262DateCopySlot

/-! Two disjoint sets of intrinsic identities. Only the local prototype
supplies getTime for the copied instance. Each realm starts with
independent writable conversion methods and its own Date prototype. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.DatePeerCopy
open Objects Dates
open Dates.FreshCopy (stamp make pair Copied)
open GeneratorMeta (key V)

abbrev Store := World Unit

inductive Origin where
  | home | peer
  deriving Lean.ToExpr

def Origin.root : Origin → ObjectId
  | .home => 0
  | .peer => 10

def Origin.proto (s : Origin) := s.root + 1
def Origin.fn (s : Origin) := s.root + 2
def Origin.obj (s : Origin) := s.root + 3
def Origin.time (s : Origin) := s.root + 4

def ctor (s : Origin) : Object :=
  {prototype:=some s.fn,properties:=[(key "prototype",.data (.object s.proto) false false false)]}

def descriptor (v : V) := Descriptor.data v true false true

def table (s : Origin) (a b : V) : Object :=
  {prototype:=some s.obj,properties:=[(key "toString",descriptor a),
    (key "valueOf",descriptor b),(key "getTime",descriptor (.object s.time)),
    (.symbol 0,.data (.object (s.root+7)) false false true)]}

def original (s : Origin) := table s (.object (s.root+5)) (.object (s.root+6))
def fn (s : Origin) : Object := {prototype:=some s.fn}
def global (s : Origin) : Object :=
  {prototype:=some s.obj,properties:=[(key "Date",descriptor (.object s.root))]}

def portion (s : Origin) := [ctor s,original s,{prototype:=some s.obj},{},
  fn s,fn s,fn s,fn s,global s]

-- Home and peer use separate global objects. Identity 9 is reserved
-- for the Test262 host bridge. The peer is unreachable before createRealm.
def initial : Store :=
  ⟨⟨portion .home ++ [{prototype:=none}] ++ portion .peer,()⟩,fun _ => none⟩

def lookup (w : Store) (i : ObjectId) (name : String) (v : V) :=
  ∀ call, Get call w.heap i (key name) (.object i) 1 (.normal v,w.heap)

def bound (w : Store) (s : Origin) : Prop :=
  lookup w (s.root+8) "Date" (.object s.root) ∧
  lookup w s.root "prototype" (.object s.proto)

def setMethod (w : Store) (s : Origin) (name : String) (v : V) (u : Store) :=
  w.internal = u.internal ∧
  ∀ call, Objects.Set call w.heap s.proto (key name) v (.object s.proto) 1 (.normal true,u.heap)

def replace (w : Store) (s : Origin) (a b : V) : Store :=
  {w with heap := w.heap.setNode s.proto (table s a b)}

def nullValue : V := .primitive .null
def right (w : Store) (s : Origin) := replace w s (.object (s.root+5)) nullValue
def poisoned (w : Store) (s : Origin) := replace (right w s) s nullValue nullValue
def arrow (w : Store) : Store := w.push (fn .home) none
def patched (w : Store) (s : Origin) :=
  replace (arrow w) s nullValue (.object w.heap.nodes.length)

structure Writes (w : Store) (s : Origin) : Prop where
  resolved : bound w s
  inner : setMethod w s "valueOf" nullValue (right w s)
  outer : setMethod (right w s) s "toString" nullValue (poisoned w s)
  value : lookup (poisoned w s) s.proto "valueOf" nullValue
  text : lookup (poisoned w s) s.proto "toString" nullValue

structure Override (w : Store) (s : Origin) : Prop where
  resolved : bound w s
  fresh : w.heap.node w.heap.nodes.length = none
  function : (arrow w).heap.node w.heap.nodes.length = some (fn .home)
  write : setMethod (arrow w) s "valueOf" (.object w.heap.nodes.length) (patched w s)
  value : lookup (patched w s) s.proto "valueOf" (.object w.heap.nodes.length)
  text : lookup (patched w s) s.proto "toString" nullValue

theorem independent : Origin.home.proto ≠ Origin.peer.proto ∧
    Origin.home.root ≠ Origin.peer.root ∧ Origin.home.time ≠ Origin.peer.time := by decide

theorem first : Writes initial .home :=
  ⟨⟨fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩,
    ⟨rfl,fun _ => set_iff.mpr rfl⟩,⟨rfl,fun _ => set_iff.mpr rfl⟩,
    fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩

end JsProof.Test262.DatePeerCopy
