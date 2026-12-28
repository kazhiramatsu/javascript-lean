import ObjectRegExpRejected

/-! Primitive pattern and flags constructor path for ordinary
RegExp calls or construction. Any subsequent syntax classifier can
be used if the caller proves its positive rejection criterion.
Unrecognized input is unsupported. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSyntaxError
open Values (Text)
open RegExpConstructor (Ops protoKey raw convert Converted convert_iff)
open RegExpFault (Input fault)
open Outcome (after)
variable {S : Type}

abbrev Verdict := Text → Text → Bool

def validate (test : Verdict) (proto : ObjectId) (s f : Text) (h : Heap S) :
    Option (Outcome S Value) :=
  if test s f then
    let (i,u) := h.allocate (fault proto)
    some (.throwValue (.object i),u)
  else none

def enter (ops : Ops S) (test : Verdict) (proto : ObjectId) (x : Input)
    (v : Value) (h : Heap S) : Option (Outcome S Value) :=
  if v = .object ops.proto then
    let t := (h.allocate (raw ops.proto)).2
    after (convert ops t x.value) fun s u =>
      after (convert ops u x.options) (validate test proto s)
  else none

def run (ops : Ops S) (test : Verdict) (proto : ObjectId) (x : Input) (h : Heap S) :=
  after (ops.strings.isRegExp h x.value) fun branded t =>
    if branded then none
    else after (get ops.getter t ops.ctor protoKey (.object ops.ctor) ops.fuel)
      (enter ops test proto x)

def Raised (ops : Ops S) (test : Verdict) (proto : ObjectId) (x : Input)
    (h : Heap S) (i : ObjectId) (u : Heap S) :=
  ∃ j t, h.allocate (raw ops.proto) = (j,t) ∧ h.node j = none ∧
    t.node j = some (raw ops.proto) ∧
    Converted ops t x.value (.normal x.pattern,t) ∧ Converted ops t x.options (.normal x.code,t) ∧
    test x.pattern x.code = true ∧ t.allocate (fault proto) = (i,u) ∧
    t.node i = none ∧ u.node i = some (fault proto) ∧ i ≠ j ∧ u.node j = some (raw ops.proto) ∧
    (∀ k o, h.node k = some o → u.node k = some o) ∧
    run ops test proto x h = some (.throwValue (.object i),u)

variable {ops : Ops S} {h : Heap S} {x : Input} {test : Verdict}

theorem converted (ok : Strings.allowed x.pattern && Strings.allowed x.code)
    (ops : Ops S) (t : Heap S) :
    convert ops t x.value = some (.normal x.pattern,t) ∧
    convert ops t x.options = some (.normal x.code,t) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · exact Strings.MatchCreation.primitive a ops.strings t
  · obtain ⟨_,f⟩ := x
    cases f with
    | none => rfl
    | some => exact Strings.MatchCreation.primitive b ops.strings t

theorem raised (primitive : ops.strings.isRegExp h x.value = some (.normal false,h))
    (parent : Get ops.getter h ops.ctor protoKey (.object ops.ctor) ops.fuel
      (.normal (.object ops.proto),h))
    (small : Strings.allowed x.pattern && Strings.allowed x.code)
    (bad : test x.pattern x.code = true) (proto : ObjectId) :
    let t := (h.allocate (raw ops.proto)).2
    let out := t.allocate (fault proto)
    Raised ops test proto x h out.1 out.2 := by
  let t := (h.allocate (raw ops.proto)).2
  have placed := h.node_allocate (raw ops.proto)
  obtain ⟨a,b⟩ := converted small ops t
  refine ⟨_,t,rfl,h.allocate_fresh (raw ops.proto),placed,convert_iff.mp a,convert_iff.mp b,bad,rfl,
    t.allocate_fresh (fault proto),t.node_allocate (fault proto),?_,Heap.allocate_preserves placed (fault proto),?_,?_⟩
  · change t.nodes.length ≠ h.nodes.length
    dsimp only [t,Heap.allocate]
    rw [List.length_append,List.length_singleton]
    exact Nat.succ_ne_self _
  · intro k o prior
    exact Heap.allocate_preserves (Heap.allocate_preserves prior (raw ops.proto)) (fault proto)
  · rw [run,primitive]
    change after (get ops.getter h ops.ctor protoKey (.object ops.ctor) ops.fuel)
      (enter ops test proto x) = _
    rw [get_iff.mp parent]
    change enter ops test proto x (.object ops.proto) h = _
    rw [enter,ite_eq_left rfl]
    change after (convert ops t x.value) _ = _
    rw [a]
    change after (convert ops t x.options) _ = _
    rw [b]
    change validate test proto x.pattern x.code t = _
    rw [validate,ite_eq_left bad]

theorem interrupted {A : Type} (hit : Raised ops test proto x h i u)
    (next : Value → Heap S → Option (Outcome S A)) :
    after (run ops test proto x h) next = some (.throwValue (.object i),u) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,done⟩ := hit
  rw [done];rfl

end JsProof.Objects.RegExpSyntaxError
