import ObjectTagProxy

/-!
The classification may be invalidated by user code while reading the tag.
A revoked target during IsArray fails before any Get. A revocation during
Get leaves the previously computed built-in tag available as fallback.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Tagging
open Values

variable {S : Type} {h t u : Heap S} {ops : Operations S} {i : ObjectId}
  {s : Text} {v : Value} {array : Bool}

theorem before_get (error : Arrays.classify ops.brands h (.object i) h.nodes.length =
    some .typeError) :
    run ops h (.object i) = some (.typeError,h) := by
  rw [coerced (i := i) (t := h) rfl,finish,error]

theorem observed (measured : Arrays.classify ops.brands h (.object i) h.nodes.length =
    some (.normal array))
    (got : ops.get h i tagKey (.object i) = some (.normal v,t)) :
    run ops h (.object i) = some (.normal (render (builtin array (ops.slots h i)) v),t) := by
  rw [coerced (i := i) (t := h) rfl,finish,measured,got]
  rfl

theorem getter_exception (measured : Arrays.classify ops.brands h (.object i) h.nodes.length =
    some (.normal array))
    (bad : ops.get h i tagKey (.object i) = some (.throwValue v,t)) :
    run ops h (.object i) = some (.throwValue v,t) := by
  rw [coerced (i := i) (t := h) rfl,finish,measured,bad]
  rfl

theorem override_tag (measured : Arrays.classify ops.brands h (.object i) h.nodes.length =
    some (.normal array))
    (got : ops.get h i tagKey (.object i) = some (.normal (.primitive (.text s)),t)) :
    run ops h (.object i) = some (.normal (surround s),t) :=
  observed measured got

theorem fallback {x : Text} (other : ∀ units, v ≠ .primitive (.text units)) :
    render x v = surround x := by
  cases v with
  | primitive d =>
    cases d with
    | text s => exact False.elim (other s rfl)
    | _ => rfl
  | _ => rfl

theorem original_class (measured : Arrays.classify ops.brands h (.object i) h.nodes.length =
    some (.normal array))
    (got : ops.get h i tagKey (.object i) = some (.normal v,t))
    (other : ∀ units, v ≠ .primitive (.text units)) :
    run ops h (.object i) =
      some (.normal (surround (builtin array (ops.slots h i))),t) := by
  rw [observed measured got,fallback other]

theorem array_before_revocation {hooks : Proxies.Hooks S} {call : Calls S}
    {goal owner fn : ObjectId} {o : Object} {n : Nat}
    (reader : ops.get = dispatch hooks call)
    (size : h.nodes.length = n+1)
    (measured : Arrays.classify ops.brands h (.object i) h.nodes.length =
      some (.normal true))
    (live : hooks.link h i = .live goal owner)
    (ordinary : hooks.link h goal = .ordinary)
    (chosen : hooks.lookup h owner .read = (.normal (some fn),t))
    (returned : hooks.read t fn owner goal tagKey (.object i) = (.normal .undef,u))
    (node : u.node goal = some o)
    (missing : o.own tagKey = none) (revoked : hooks.link u i = .revoked) :
    run ops h (.object i) = some (.normal (surround (ascii "Array")),u) ∧
      hooks.link u i = .revoked := by
  have got : ops.get h i tagKey (.object i) = some (.normal .undef,u) := by
    rw [reader,dispatch,size,after_trap live ordinary chosen returned node,missing]
    rfl
  exact ⟨observed measured got,revoked⟩

theorem no_tag (node : Arrays.classify ops.brands h (.object i) h.nodes.length =
    some (.normal array)) {call : Calls S}
    (get : ops.get h i tagKey (.object i) =
      Objects.get call h i tagKey (.object i) h.nodes.length)
    (absent : Search h i tagKey h.nodes.length none) :
    run ops h (.object i) =
      some (.normal (surround (builtin array (ops.slots h i))),h) := by
  have output : ops.get h i tagKey (.object i) = some (.normal .undef,h) := by
    rw [get]
    exact get_iff.mp ⟨_,absent,.absent⟩
  exact observed node output

end JsProof.Objects.Tagging
