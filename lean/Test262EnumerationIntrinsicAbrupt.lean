import Test262EnumerationIntrinsicTamper

/-! Abrupt enumeration observes the thrown object's constructor and
the order and receiver of every accessor invocation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EnumerationIntrinsic
open Objects
open DescriptorScripts (root)
open BoundInvocation (key)

structure Access where
  name : String
  body : Thrower
  deriving Repr, Lean.ToExpr

structure Abrupt where
  first : Access
  second : Access
  method : Objects.Enumerate.Kind
  expected : Failure
  deriving Repr, Lean.ToExpr

def receiver := initial.nodes.length
def earlier := receiver + 1
def later := receiver + 2

def source (a : Abrupt) : Object :=
  {prototype := some root,properties :=
    [(key a.first.name,.accessor (some earlier) none true true),
     (key a.second.name,.accessor (some later) none true true)]}

def ready (a : Abrupt) : World :=
  ⟨initial.nodes ++ [source a,fn,fn],
    {callbacks := [(earlier,a.first.body),(later,a.second.body)]}⟩

def selected : Objects.Enumerate.Kind → Method
  | .entries => .entries
  | .values => .values
  | .keys => .keys

theorem prepared (a : Abrupt) :
    (ready a).node receiver = some (source a) ∧
    (ready a).extra.callbacks.lookup earlier = some a.first.body ∧
    (ready a).extra.callbacks.lookup later = some a.second.body ∧
    Resolved (ready a) (selected a.method) (.object (selected a.method).index) := by
  refine ⟨rfl,rfl,rfl,resolved ?_⟩
  cases k : a.method <;> rfl

def firstOnly : List Effect → Bool
  | [⟨id,.object self,[]⟩] => id == earlier && self == receiver
  | _ => false

theorem no_later {es} (ok : firstOnly es = true) :
    es = [⟨earlier,.object receiver,[]⟩] := by
  unfold firstOnly at ok
  split at ok
  · obtain ⟨id,r⟩ := Bool.and_eq_true_iff.mp ok
    cases Nat.eq_of_beq_eq_true id
    cases Nat.eq_of_beq_eq_true r
    rfl
  · cases ok

def abort (a : Abrupt) : Option World := do
  let trace ← Objects.Enumerate.run ops (ready a) (.enumerable a.method) (.object receiver)
  let .throwValue (.object e) := trace.result | none
  let ctor ← read trace.heap e (key "constructor")
  guard (Properties.same ctor (.object a.expected.ctor))
  guard (firstOnly trace.heap.extra.calls)
  return trace.heap

def Aborted (a : Abrupt) (t : World) :=
  Resolved (ready a) (selected a.method) (.object (selected a.method).index) ∧
  ∃ r e, Objects.Enumerate.Enumerates ops (ready a) (.enumerable a.method)
    (.object receiver) r ∧ r.result = .throwValue (.object e) ∧ r.heap = t ∧
    Reads t e (key "constructor") (.object a.expected.ctor) ∧
    t.extra.calls = [⟨earlier,.object receiver,[]⟩]

theorem aborted {a t} (ok : abort a = some t) : Aborted a t := by
  obtain ⟨r,exec,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  · next e eq =>
    obtain ⟨ctor,seen,more⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨expected,last⟩ := DescriptorScripts.guard_then.mp more
    obtain ⟨only,finished⟩ := DescriptorScripts.guard_then.mp last
    cases finished
    cases (Properties.same_iff _ _).mp expected
    exact ⟨(prepared a).2.2.2,r,e,Objects.Enumerate.run_iff.mp exec,eq,rfl,reads seen,
      no_later only⟩
  · cases rest

end JsProof.Test262.EnumerationIntrinsic
