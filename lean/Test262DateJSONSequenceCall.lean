import Test262DateJSONSequenceHooks

/-! The final object and the object captured by its function expression are allocated independently. The subsequent invocation uses the captured function via Function.prototype.call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateJSONSequence
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V str flag num ascii)
open Dates.CallNow (Reading)

def finalMembers : Members := [(.iso,.ordinary true .captured)]

def saveOriginal (h : H) (i : ObjectId) : H :=
  {h with extra:={h.extra with original:=some i}}

def saveResult (h : H) (j : ObjectId) : H :=
  {h with extra:={h.extra with result:=some j}}

def setup (h : H) : Option H := do
  let m ← build h finalMembers
  let t := saveOriginal m h.nodes.length
  let (j,u) := t.allocate empty
  guard (h.nodes.length ≠ j)
  return called (saveResult u j) false

structure Setup (h t : H) : Prop where
  identities : ∃ m j, build h finalMembers = some m ∧
    m.node j = none ∧ t.node j = some empty ∧
    t.extra.original = some h.nodes.length ∧ t.extra.result = some j ∧
    h.nodes.length ≠ j ∧ t.extra.called = .flag false ∧
    ∀ i o, m.node i = some o → t.node i = some o

theorem prepared {h t} (ok : setup h = some t) : Setup h t := by
  obtain ⟨m,ob,hg⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,different,ret⟩ := Assign.bind_some_iff.mp hg
  cases ret
  let u := saveOriginal m h.nodes.length
  exact ⟨m,_,ob,m.allocate_fresh empty,u.node_allocate empty,rfl,rfl,guarded different,rfl,
    fun _ _ old => Heap.allocate_preserves (h:=u) old _⟩

inductive Receiver where
  | undef
  | null
  | literal (props : Members)
  | named
  deriving Lean.ToExpr

def actual (h : H) : Receiver → Option (V × H)
  | .undef => some (.undef,h)
  | .null => some (.primitive .null,h)
  | .literal xs => do return (.object h.nodes.length,← build h xs)
  | .named => do return (.object (← h.extra.original),h)

inductive Actual (h : H) : Receiver → V → H → Prop where
  | undef : Actual h .undef .undef h
  | null : Actual h .null (.primitive .null) h
  | literal : h.node h.nodes.length = none →
      (h.allocate empty).2.node h.nodes.length = some empty →
      Filled h.nodes.length xs (h.allocate empty).2 m →
      Actual h (.literal xs) (.object h.nodes.length) m
  | named : h.extra.original = some i → Actual h .named (.object i) h

theorem argument {h r v m} (ok : actual h r = some (v,m)) : Actual h r v m := by
  cases r with
  | undef => cases ok; exact .undef
  | null => cases ok; exact .null
  | literal xs =>
    obtain ⟨_,created,got⟩ := Assign.bind_some_iff.mp ok
    cases got
    obtain ⟨f,n,p⟩ := built created
    exact .literal f n p
  | named =>
    obtain ⟨_,id,got⟩ := Assign.bind_some_iff.mp ok
    cases got
    exact .named id

def available (h : H) :=
  decide (h.node 11 = some method) &&
  decide (h.node 3 = some (DateRealm.Example.box "call" 4))

theorem loaded {h} (ok : available h = true) : DateJSONRealm.Invocable h := by
  obtain ⟨f,p⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨rfl,fun _ =>
    ⟨_,Search.parent (of_decide_eq_true f) rfl rfl
      (.own (of_decide_eq_true p) (Object.own_put _ _ _)),.data⟩⟩

def call (h : H) (r : Receiver) : Option Out := do
  guard (available h)
  let (v,m) ← actual h r
  ToJSON.run ops m v

def Called (h : H) (r : Receiver) (out : Out) :=
  DateJSONRealm.Invocable h ∧ ∃ v m, Actual h r v m ∧ ToJSON.Steps ops m v out

theorem invoked {h r out} (ok : call h r = some out) : Called h r out := by
  obtain ⟨_,yes,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,m⟩,arg,u⟩ := Assign.bind_some_iff.mp next
  exact ⟨loaded (guarded yes),v,m,argument arg,ToJSON.run_iff.mp u⟩

end JsProof.Test262.DateJSONSequence
