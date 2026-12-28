import Test262RegExpZeroGetter

/-! Install the callback as the actual exec value. The separately
allocated toString or valueOf closure raises Test262Error only when
its identity is called with the empty argument list. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpZero
open Objects
open Values (Text)
open StringScripts (State World raiseError)
open RegExpClosures (localVar Reply)
open StringMatchIterator (builtinExec)
variable {c : Context} {s : Text} {h : World}

def callable (c : Context) (h : World) (v : Objects.Value) :=
  decide (v = .object c.fn) || decide (localVar h poison = some v) ||
    StringScripts.callable h v

def call (c : Context) (h : World) (fn self : Objects.Value)
    (args : List Objects.Value) : Option Reply :=
  if fn = .object c.fn then
    match args with
    | [.primitive (.text _)] => if self = .object c.id then execute c.plan h else none
    | _ => none
  else if localVar h poison = some fn then
    if args.isEmpty then some (raiseError h) else none
  else StringCalls.call h fn self args

theorem invoked (c : Context) (h : World) (s : Text) :
    callable c h (.object c.fn) = true ∧
      call c h (.object c.fn) (.object c.id) [text s] = execute c.plan h := by
  constructor
  · rw [callable,decide_eq_true rfl];rfl
  · unfold call text
    rw [ite_eq_left rfl]
    exact ite_eq_left rfl

theorem raised (id : localVar h poison = some fn) (other : fn ≠ .object c.fn) :
    callable c h fn = true ∧ call c h fn self [] = some (raiseError h) := by
  constructor
  · rw [callable,decide_eq_false other,decide_eq_true id];rfl
  · unfold call
    rw [ite_eq_right other,ite_eq_left id]
    rfl

def native (c : Context) : RegExpUnit.Ops State :=
  {RegExpSteps.ops with
    getter := read c
    strings.conversion.callable := callable c
    strings.conversion.call := call c}

def ops (c : Context) : Objects.RegExpMatches.Ops State where
  exec := RegExpCore.dispatch (native c) (fun i => if i = c.id then some c.source.code else none)
    builtinExec
  flagsGetter := StringFlags.accessor
  arrayPrototype := RegExpSteps.ops.arrayPrototype
  budget := fun s => s.length + 3

theorem dynamic (distinct : c.fn ≠ builtinExec) (h : World) (s : Text) :
    RegExpExec.call (ops c).exec c.id s (.object c.fn) h = execute c.plan h := by
  have ne : Objects.Value.object c.fn ≠ .object builtinExec :=
    fun eq => distinct (Objects.Value.object.inj eq)
  change RegExpCore.invoke (native c) _ builtinExec h (.object c.fn)
    (.object c.id) [.primitive (.text s)] = _
  rw [RegExpCore.invoke,ite_eq_right ne]
  exact (invoked c h s).2

theorem late_error {n i array : Nat} {q : RegExpExec.Request}
    (commit : Objects.RegExpMatches.Appended h array n [] t)
    (get : RegExpExec.Read (ops c).exec t q.receiver RegExpExec.lastKey (.normal v,u))
    (bad : Strings.Coerced (ops c).exec.strings u v .number (ops c).exec.strings.codec.asNumber
      (.throwValue e,z)) :
    Objects.RegExpMatches.commit (ops c).exec q array n i [] h = some (.throwValue e,z) :=
  Objects.RegExpMatches.empty commit (.normal get (.thrown bad))

theorem late_write {n i array : Nat} {q : RegExpExec.Request}
    (commit : Objects.RegExpMatches.Appended h array n [] t)
    (get : RegExpExec.Read (ops c).exec t q.receiver RegExpExec.lastKey (.normal v,u))
    (number : Strings.Coerced (ops c).exec.strings u v .number (ops c).exec.strings.codec.asNumber
      (.normal x,w))
    (refused : Objects.Set (ops c).exec.setter w q.receiver RegExpExec.lastKey
       (.primitive (.number (RegExpExec.index q.subject q.unicode x))) (.object q.receiver)
       (ops c).exec.fuel (.normal false,z)) :
    Objects.RegExpMatches.commit (ops c).exec q array n i [] h = some (.typeError,z) :=
  Objects.RegExpMatches.empty commit (.normal get (.normal number (.normal refused rfl)))

theorem skipped {n i array : Nat} {q : RegExpExec.Request}
    (nonempty : s ≠ []) (commit : Objects.RegExpMatches.Appended h array n s t) :
    Objects.RegExpMatches.commit (ops c).exec q array n i s h = some (.normal (some i),t) :=
  Objects.RegExpMatches.nonempty nonempty commit

end JsProof.Test262.RegExpZero
