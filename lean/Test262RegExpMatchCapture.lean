import Test262RegExpMatchIteratorRun

/-! A zero-formal species constructor receives the original matcher
and the converted flags string. Capturing arguments and incrementing
the counter happen before returning a new literal. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatchSnapshot
open Objects
open Values (Text Datum)
open RegExpMatch
open StringScripts (World)
open RegExpExecArguments (Slots reset read Saw saw counted)

structure Body where
  slots : Slots
  returned : Literal
  deriving Lean.ToExpr

structure Checks where
  count : Datum
  length : Datum
  flags : Text
  deriving Lean.ToExpr

def invoke : Callback Body := fun b h _ argv => do
  let (i,t) := h.allocate (Arguments.visible 0 argv)
  let u ← StringScripts.bump (some b.slots.count) t
  let w := {u with extra.locals := ⟨b.slots.args,.object i,false⟩ :: u.extra.locals}
  let (j,r) := StringFlags.create ⟨w,{}⟩ b.returned.flags
  return (.normal ⟨j,some b.returned.pattern.source,some b.returned.flags⟩,r.heap)

theorem passed (i : ObjectId) (flags : Text) :
    let a := Arguments.visible 0 (args i flags)
    a.own Assign.lengthKey = some (Arguments.size 2) ∧
    a.own (Assign.indexKey 0) = some (.fresh (.object i)) ∧
    a.own (Assign.indexKey 1) = some (.fresh (.primitive (.text flags))) :=
  ⟨Arguments.initial_length _ _,Arguments.initial_index 0 _ 0
    (show 2 ≤ Arrays.maxLength by decide) (by decide),Arguments.initial_index 0 _ 1
    (show 2 ≤ Arrays.maxLength by decide) (by decide)⟩

theorem invoked (ok : invoke b h j argv = some (c,t)) :
    ∃ i u k, h.allocate (Arguments.visible 0 argv) = (i,u) ∧ h.node i = none ∧
      t.extra.ticks = b.slots.count :: h.extra.ticks ∧
      t.node k = some StringFlags.literal ∧
      c = .normal ⟨k,some b.returned.pattern.source,some b.returned.flags⟩ := by
  unfold invoke at ok
  split at ok
  next i u alloc =>
    obtain ⟨w,inc,finish⟩ := Assign.bind_some_iff.mp ok
    cases finish
    have fresh := h.allocate_fresh (Arguments.visible 0 argv)
    have ticks := (StringScripts.incremented inc).1
    rw [alloc] at fresh
    have keep : u.extra = h.extra := by
      have eq := congrArg Prod.snd alloc
      change _ = u at eq
      rw [← eq]
      rfl
    rw [keep] at ticks
    exact ⟨i,u,_,alloc,fresh,ticks,Heap.node_allocate _ StringFlags.literal,rfl⟩

def begin (x : Literal) (b : Body) :=
  let r := {x.realm with heap := reset x.realm.heap b.slots}
  withFunction x.pattern r b

def originalArgument (h : World) (i : ObjectId) :=
  match StringMutation.read h i (Assign.indexKey 0) with
  | some (.object j,_) => decide (j = literalId)
  | _ => false

def observe (h : World) (b : Body) (x : Checks) :=
  match h.extra.read b.slots.args with
  | some (.object i) =>
    ((counted h b.slots.count x.count && read h i Assign.lengthKey x.length) &&
      originalArgument h i) && read h i (Assign.indexKey 1) (.text x.flags)
  | _ => false

def Observed (h : World) (b : Body) (x : Checks) :=
  ∃ d i, h.extra.read b.slots.count = some (.primitive d) ∧ Harness.same d x.count = true ∧
    h.extra.read b.slots.args = some (.object i) ∧ Saw h i Assign.lengthKey x.length ∧
    Get StringScripts.getter h i (Assign.indexKey 0) (.object i) 3 (.normal (.object literalId),h) ∧
    Saw h i (Assign.indexKey 1) (.text x.flags)

theorem original (ok : originalArgument h i = true) :
    Get StringScripts.getter h i (Assign.indexKey 0) (.object i) 3
      (.normal (.object literalId),h) := by
  unfold originalArgument at ok
  cases found : StringMutation.read h i (Assign.indexKey 0) with
  | none => rw [found] at ok;cases ok
  | some p =>
    obtain ⟨v,t⟩ := p
    rw [found] at ok
    cases v with
    | symbol | primitive => cases ok
    | object j =>
      have same : j = literalId := of_decide_eq_true ok
      have heap := RegExpExecReuse.preserved found
      subst j t
      exact StringMutation.read_iff.mp found

theorem observed (ok : observe h b x = true) : Observed h b x := by
  unfold observe at ok
  cases captured : h.extra.read b.slots.args with
  | none => rw [captured] at ok;cases ok
  | some a =>
    rw [captured] at ok
    cases a with
    | primitive | symbol => cases ok
    | object i =>
      obtain ⟨both,flags⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨first,receiver⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨count,length⟩ := Bool.and_eq_true_iff.mp first
      unfold counted at count
      cases ticks : h.extra.read b.slots.count with
      | none => rw [ticks] at count;cases count
      | some v =>
        rw [ticks] at count
        cases v with
        | object | symbol => cases count
        | primitive d =>
          exact ⟨d,i,ticks,count,captured,saw length,original receiver,saw flags⟩

end JsProof.Test262.RegExpMatchSnapshot
