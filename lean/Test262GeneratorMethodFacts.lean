import Test262GeneratorMethodSafety

/-!
General resumption and argument laws. First inputs are ignored.
Sent values become the result of the paused expression. A counted
loop exposes the old counter before increment. Completion is permanent.
Initial actual argument data are connected to the object slot theorem.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMethod
open Values Objects

theorem ignored_first (h : Memory) (frame : Frame) (x y : V) :
    resume h x (.suspendedStart frame) = resume h y (.suspendedStart frame) := rfl

theorem returns_sent (h : Memory) (f : Frame) (sent : V) (rest : List Op) :
    resume h sent (.suspendedYield {f with code := .finish::rest} []) =
      some ⟨h,.completed,.normal ⟨sent,true⟩⟩ := rfl

theorem yields_sent (h : Memory) (f : Frame) (sent : V) (ps : List Frame) (rest : List Op) :
    resume h sent (.suspendedYield {f with code := .pause::rest} ps) =
      some ⟨h,.suspendedYield {f with code := rest} ps,.normal ⟨sent,false⟩⟩ := rfl

theorem selects_only_one (h : Memory) (f : Frame) (sent : V) (ps : List Frame)
    (yes no : Pause) (rest : List Op) :
    tick ⟨h,{f.push sent with code := .choose yes no :: rest},ps⟩ =
      some (.more ⟨h,{f with code :=
        (if Objects.Properties.truthy sent then yes else no).compile ++ rest},ps⟩) := rfl

theorem delegation_fallthrough (h : Memory) (f caller : Frame) (ps : List Frame) :
    tick ⟨h,{f with code := []},caller::ps⟩ =
      some (.more ⟨h,caller.push .undef,ps⟩) := rfl

theorem delegation_returns (h : Memory) (v : V) (f caller : Frame) (ps : List Frame) :
    tick ⟨h,{f.push v with code := [.finish]},caller::ps⟩ =
      some (.more ⟨h,caller.push v,ps⟩) := rfl

theorem counter_pauses (h : Memory) (f : Frame) (i remaining : Nat) (ps : List Frame) :
    drive 2 ⟨h,{f with code := counting i (remaining+1)},ps⟩ =
      some ⟨h,.suspendedYield {f with code := .drop::counting (i+1) remaining} ps,
        .normal ⟨.primitive (.number (.ofNat i)),false⟩⟩ := rfl

theorem permanent (h : Memory) (v : V) :
    resume h v .completed = some ⟨h,.completed,.normal ⟨.undef,true⟩⟩ := rfl

theorem occupied (h : Memory) (v : V) :
    resume h v .executing = some ⟨h,.executing,.typeError⟩ := rfl

theorem first_index (strict : Bool) (d : Definition) (args : List V) (i : Nat)
    (small : args.length ≤ Arrays.maxLength) (index : i < Arrays.maxLength) :
    (d.enter strict args).slot i = some ((Arguments.atIndex args i).getD .undef) := by
  rw [Frame.slot]
  have entry : (d.enter strict args).slots.own (Assign.indexKey i) =
      (Arguments.atIndex args i).map Descriptor.fresh := Arguments.initial_index 0 args i small index
  rw [entry]
  cases Arguments.atIndex args i <;> rfl

theorem Frame.updated {f i v t} (ok : Frame.write f i v = some t) :
    t = {f with slots := f.slots.put (Assign.indexKey i) (.fresh v)} ∧
      t.slot i = some v := by
  change (match f.slots.own (Assign.indexKey i) with
    | some (.data _ true true true) =>
      some {f with slots := f.slots.put (Assign.indexKey i) (.fresh v)}
    | _ => none) = some t at ok
  split at ok
  · cases ok
    refine ⟨rfl,?_⟩
    rw [Frame.slot]
    change (match (f.slots.put (Assign.indexKey i) (.fresh v)).own (Assign.indexKey i) with
      | none => some Objects.Value.undef
      | some (.data a ..) => some a
      | _ => none) = _
    rw [Object.own_put]
    rfl
  · cases ok

theorem Frame.parameter_update {f : Frame} {i old v t}
    (actual : Arguments.atIndex f.actual i = some old)
    (write : Frame.write f i v = some t) :
    t.formal i = if f.strict then old else v := by
  obtain ⟨rfl,_⟩ := Frame.updated write
  rw [Frame.formal,Frame.link]
  change (Arguments.Binding.sync
    (match Arguments.atIndex f.actual i with
      | none => ⟨.undef,false⟩
      | some x => ⟨x,!f.strict⟩)
    ((f.slots.put (Assign.indexKey i) (.fresh v)).own (Assign.indexKey i))).value = _
  rw [actual,Object.own_put]
  cases f.strict <;> rfl

theorem Frame.omitted (f : Frame) (i : Nat) (absent : Arguments.atIndex f.actual i = none) :
    f.formal i = .undef := by
  rw [Frame.formal,Frame.link,absent]
  rfl

theorem class_strict (outside : Bool) (name key : String) (c : Code) (args : List V) :
    (Definition.enter outside ⟨⟨.prototype name,key⟩,c⟩ args).strict = true := rfl
end JsProof.Test262.GeneratorMethod
