import ObjectEnumerate

/-!
Order and failure laws for arbitrary internal methods. None denotes an
unsupported operation. A throw or TypeError preserves the precise last
post-state and records the failing request without running a continuation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Enumerate
open Values

variable {S A : Type} {ops : Ops S} {h u t : Heap S} {i : ObjectId}
  {x : A} {v err : Value} {api : Method} {kind : Kind} {name : Text}
  {rest keys : List Key} {desc : Option Descriptor} {rev : List Value}

theorem asked (req : Assign.Request A) (k : A → Phase)
    (hit : req.invoke ops.base h = some (.normal x,t)) :
    runPhase ops h (.effects (Assign.ask req) k) =
      (runPhase ops t (k x)).map (Trace.prepend [.effect (req.record (.normal x))]) := by
  simp only [runPhase,Assign.ask,Assign.Plan.run,hit,Assign.Trace.prepend,Option.map_some]
  rfl

theorem request_failed (req : Assign.Request A) (k : A → Phase)
    (hit : req.invoke ops.base h = some (.typeError,t)) :
    runPhase ops h (.effects (Assign.ask req) k) =
      some ⟨.typeError,t,[.effect (req.record .typeError)]⟩ := by
  simp only [runPhase,Assign.ask,Assign.Plan.run,hit]
  rfl

theorem request_thrown (req : Assign.Request A) (k : A → Phase)
    (hit : req.invoke ops.base h = some (.throwValue err,t)) :
    runPhase ops h (.effects (Assign.ask req) k) =
      some ⟨.throwValue err,t,[.effect (req.record (.throwValue err))]⟩ := by
  simp only [runPhase,Assign.ask,Assign.Plan.run,hit]
  rfl

theorem snapshot (listed : ops.base.keys h i = some (.normal keys,u)) (api : Method) :
    run ops h api (.object i) =
      (runPhase ops u (fromKeys api i keys)).map
        (Trace.prepend [.effect (.keys i (.normal keys))]) := by
  rw [object_start]
  exact asked (.keys i) (fromKeys api i) listed

theorem keys_failed (stop : ops.base.keys h i = some (.typeError,t)) (api : Method) :
    run ops h api (.object i) = some ⟨.typeError,t,[.effect (.keys i .typeError)]⟩ := by
  rw [object_start]
  exact request_failed (.keys i) (fromKeys api i) stop

theorem keys_thrown (stop : ops.base.keys h i = some (.throwValue err,t)) (api : Method) :
    run ops h api (.object i) =
      some ⟨.throwValue err,t,[.effect (.keys i (.throwValue err))]⟩ := by
  rw [object_start]
  exact request_thrown (.keys i) (fromKeys api i) stop

theorem skip_symbol (kind : Kind) (i : ObjectId) (sym : SymbolId)
    (rest : List Key) (rev : List Value) :
    walk kind i (.symbol sym :: rest) rev = walk kind i rest rev := rfl

theorem skip_hidden (found : ops.base.own h i (.string name) = some (.normal desc,u))
    (hidden : desc.any Descriptor.enumerable = false) (kind : Kind)
    (rest : List Key) (rev : List Value) :
    runPhase ops h (walk kind i (.string name :: rest) rev) =
      (runPhase ops u (walk kind i rest rev)).map
        (Trace.prepend [.effect (.own i (.string name) (.normal desc))]) := by
  cases kind <;>
    rw [walk,visit,asked (ops := ops) (h := h) (x := desc) (t := u)
      (.own i (.string name)) _ found,hidden] <;> rfl

theorem key_visible (found : ops.base.own h i (.string name) = some (.normal desc,u))
    (visible : desc.any Descriptor.enumerable = true) (rest : List Key) (rev : List Value) :
    runPhase ops h (walk .keys i (.string name :: rest) rev) =
      (runPhase ops u (walk .keys i rest (.primitive (.text name)::rev))).map
        (Trace.prepend [.effect (.own i (.string name) (.normal desc))]) := by
  rw [walk,visit,asked (ops := ops) (h := h) (x := desc) (t := u) (.own i (.string name)) _ found,visible]
  rfl

theorem value_visible (found : ops.base.own h i (.string name) = some (.normal desc,u))
    (visible : desc.any Descriptor.enumerable = true)
    (get : ops.base.read u i (.string name) = some (.normal v,t))
    (rest : List Key) (rev : List Value) :
    runPhase ops h (walk .values i (.string name :: rest) rev) =
      ((runPhase ops t (walk .values i rest (v::rev))).map
        (Trace.prepend [.effect (.read i (.string name) (.normal v))])).map
        (Trace.prepend [.effect (.own i (.string name) (.normal desc))]) := by
  rw [walk,visit,asked (ops := ops) (h := h) (x := desc) (t := u) (.own i (.string name)) _ found,ite_eq_left visible]
  exact congrArg (Option.map _) (asked (.read i (.string name))
    (fun x => walk .values i rest (x::rev)) get)

theorem entry_visible (found : ops.base.own h i (.string name) = some (.normal desc,u))
    (visible : desc.any Descriptor.enumerable = true)
    (get : ops.base.read u i (.string name) = some (.normal v,t))
    {j post} (made : create ops.factory t [.primitive (.text name),v] = some (j,post))
    (rest : List Key) (rev : List Value) :
    runPhase ops h (walk .entries i (.string name :: rest) rev) =
      (runPhase ops post (walk .entries i rest (.object j::rev))).map
        (Trace.prepend [.effect (.own i (.string name) (.normal desc)),
          .effect (.read i (.string name) (.normal v)),.array [.primitive (.text name),v] j]) := by
  rw [walk,visit,asked (ops := ops) (h := h) (x := desc) (t := u) (.own i (.string name)) _ found,ite_eq_left visible]
  dsimp only [nameValue]
  rw [asked (ops := ops) (h := u) (x := v) (t := t) (.read i (.string name)) _ get,runPhase,made]
  dsimp only [Option.bind,Bind.bind]
  cases runPhase ops post (walk .entries i rest (.object j::rev)) <;> rfl

theorem own_thrown (stop : ops.base.own h i (.string name) = some (.throwValue err,t))
    (kind : Kind) (rest : List Key) (rev : List Value) :
    runPhase ops h (walk kind i (.string name :: rest) rev) =
      some ⟨.throwValue err,t,[.effect (.own i (.string name) (.throwValue err))]⟩ := by
  cases kind <;> rw [walk,visit] <;>
    exact request_thrown (.own i (.string name)) _ stop

theorem read_thrown (found : ops.base.own h i (.string name) = some (.normal desc,u))
    (visible : desc.any Descriptor.enumerable = true)
    (stop : ops.base.read u i (.string name) = some (.throwValue err,t))
    (reads : kind = .values ∨ kind = .entries) (rest : List Key) (rev : List Value) :
    runPhase ops h (walk kind i (.string name :: rest) rev) =
      some ⟨.throwValue err,t,[.effect (.own i (.string name) (.normal desc)),
        .effect (.read i (.string name) (.throwValue err))]⟩ := by
  rcases reads with rfl | rfl
  all_goals
    rw [walk,visit,asked (ops := ops) (h := h) (x := desc) (t := u)
      (.own i (.string name)) _ found,ite_eq_left visible]
    rw [request_thrown (ops := ops) (h := u) (err := err) (t := t)
      (.read i (.string name)) _ stop]
    rfl

end JsProof.Objects.Enumerate
