import ObjectAssignTrace

/-! ECMA-262 (2025), §20.1.2.1. Inputs here are already evaluated
argument values. The target conversion runs first. Sources are processed
one at a time. The list of keys is fixed for one source while descriptors
are obtained afresh and may have changed since the initial enumeration. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Assign
variable {S A B : Type}

def toObject : Value → Plan ObjectId
  | .object i => .done i
  | .primitive .undef | .primitive .null => .typeError
  | value => ask (.box value)

def requireWrite : Bool → Plan Unit
  | true => .done ()
  | false => .typeError

def afterOwn (target source : ObjectId) (key : Key) (found : Option Descriptor) : Plan Unit :=
  if found.any Descriptor.enumerable then
    .step (.read source key) fun v => .step (.write target key v) requireWrite
  else .done ()

def copyKey (target source : ObjectId) (key : Key) : Plan Unit :=
  .step (.own source key) (afterOwn target source key)

def copyObject (target source : ObjectId) : Plan Unit :=
  .step (.keys source) (each (copyKey target source))

def copySource (target : ObjectId) : Value → Plan Unit
  | .primitive .undef | .primitive .null => .done ()
  | source => (toObject source).bind (copyObject target)

def transfer (target : ObjectId) (sources : List Value) : Plan Value :=
  (each (copySource target) sources).bind (fun _ => .done (.object target))

def program (target : Value) (sources : List Value) : Plan Value :=
  (toObject target).bind (fun i => transfer i sources)

def run (ops : Ops S) (h : Heap S) (target : Value) (sources : List Value) :
    Option (Trace S Value) :=
  (program target sources).run ops h

def Assigns (ops : Ops S) (h : Heap S) (target : Value) (sources : List Value)
    (out : Trace S Value) : Prop := Executes ops h (program target sources) out

variable {ops : Ops S} {h h' after : Heap S} {target : Value} {sources : List Value}
  {t u : Trace S Value}

theorem assigns_iff : run ops h target sources = some t ↔ Assigns ops h target sources t :=
  run_iff

theorem Assigns.deterministic (left : Assigns ops h target sources t)
    (right : Assigns ops h target sources u) : t = u :=
  Executes.deterministic left right

theorem Assigns.replay (steps : Assigns ops h target sources t) :
    Replay ops h t.events t.heap := Executes.replay steps

theorem null_target (ops : Ops S) (h : Heap S) (sources : List Value) :
    run ops h (.primitive .null) sources = some ⟨.typeError,h,[]⟩ := rfl

theorem undefined_target (ops : Ops S) (h : Heap S) (sources : List Value) :
    run ops h .undef sources = some ⟨.typeError,h,[]⟩ := rfl

theorem object_only (ops : Ops S) (h : Heap S) (i : ObjectId) :
    run ops h (.object i) [] = some ⟨.normal (.object i),h,[]⟩ := rfl

theorem skip_nullish (ops : Ops S) (h : Heap S) (i : ObjectId) (xs : List Value) :
    run ops h (.object i) (.primitive .null :: xs) = run ops h (.object i) xs ∧
    run ops h (.object i) (.undef :: xs) = run ops h (.object i) xs := ⟨rfl,rfl⟩

-- Every successful execution on an object target returns that same
-- object identity, even when its properties have been changed.
theorem result_identity {i : ObjectId} {v : Value} {es : List Event}
    (ok : run ops h (.object i) sources = some ⟨.normal v,after,es⟩) : v = .object i := by
  change (transfer i sources).run ops h = _ at ok
  rw [transfer,Plan.run_bind] at ok
  cases hit : (each (copySource i) sources).run ops h with
  | none => rw [hit] at ok; cases ok
  | some out =>
    rw [hit] at ok
    obtain ⟨result,h',log⟩ := out
    cases result <;> cases ok
    rfl

def finish (target : ObjectId) (out : Option (Trace S Unit)) : Option (Trace S Value) :=
  follow out (fun _ h => some ⟨.normal (.object target),h,[]⟩)

theorem transfer_run (ops : Ops S) (h : Heap S) (i : ObjectId) (xs : List Value) :
    run ops h (.object i) xs = finish i ((each (copySource i) xs).run ops h) := by
  change (transfer i xs).run ops h = _
  rw [transfer,Plan.run_bind]
  rfl

theorem sources_append (ops : Ops S) (h : Heap S) (i : ObjectId) (xs ys : List Value) :
    run ops h (.object i) (xs ++ ys) =
      follow (run ops h (.object i) xs) (fun _ h' => run ops h' (.object i) ys) := by
  rw [transfer_run,each_append,finish,follow_assoc,transfer_run,finish]
  cases (each (copySource i) xs).run ops h with
  | none => rfl
  | some out =>
    obtain ⟨result,h',es⟩ := out
    cases result with
    | normal =>
      change (finish i ((each (copySource i) ys).run ops h')).map (Trace.prepend es) =
        (run ops h' (.object i) ys).map (Trace.prepend (es ++ []))
      rw [transfer_run,List.append_nil]
    | _ => rfl

theorem sources_failed {i : ObjectId} {es : List Event} (tail : List Value)
    (stop : run ops h (.object i) sources = some ⟨.typeError,after,es⟩) :
    run ops h (.object i) (sources ++ tail) = some ⟨.typeError,after,es⟩ := by
  rw [sources_append,stop]
  rfl

theorem sources_thrown {i : ObjectId} {err : Value} {es : List Event} (tail : List Value)
    (stop : run ops h (.object i) sources = some ⟨.throwValue err,after,es⟩) :
    run ops h (.object i) (sources ++ tail) = some ⟨.throwValue err,after,es⟩ := by
  rw [sources_append,stop]
  rfl

end JsProof.Objects.Assign
