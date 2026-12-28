import ObjectRegExpReplace

/-! The common abrupt path through RegExp.prototype[@@match] and
RegExp.prototype[@@replace] in ECMA-262 (2025) §§22.2.6.8 and
22.2.6.11. The two methods may observe different input heaps at
the flag read, since only replace first prepares the replacement. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpFlagError
open RegExpMatches (Ops)
open RegExpReplace (prepare Prepared Renderer)
open Values (Text)

variable {S : Type} {ops : Ops S} {h : Heap S} {i : ObjectId}

def Coerced (ops : Ops S) (h : Heap S) (v : Value) :=
  Strings.Coerced ops.exec.strings h v .string ops.exec.strings.codec.asText

def Accessed (ops : Ops S) (h : Heap S) (i : ObjectId) :=
  RegExpFlags.Accessed ops.exec.getter ops.flagsGetter ops.exec.fuel h i
    Strings.Protocol.flags

inductive Stops (ops : Ops S) (h : Heap S) (i : ObjectId) : Value → Heap S → Prop where
  | read : Accessed ops h i (.throwValue e,t) → Stops ops h i e t
  | convert : Accessed ops h i (.normal v,u) → Coerced ops u v (.throwValue e,t) →
      Stops ops h i e t

variable {t : Heap S} {e : Value}

def stop (ops : Ops S) (h : Heap S) (i : ObjectId) : Option (Outcome S Text) :=
  Outcome.after (RegExpFlags.access ops.exec.getter ops.flagsGetter ops.exec.fuel h i
      Strings.Protocol.flags)
    fun v u => Strings.toText ops.exec.strings u v

theorem stop_iff : stop ops h i = some (.throwValue e,t) ↔ Stops ops h i e t := by
  have steps : stop ops h i = some (.throwValue e,t) ↔
      Outcome.Follows (Accessed ops h i) (fun v u => Coerced ops u v) (.throwValue e,t) :=
    Outcome.after_iff (fun _ => RegExpFlags.access_iff) fun _ _ => Strings.coerce_iff
  rw [steps]
  constructor
  · intro hit
    cases hit with
    | thrown failed => exact .read failed
    | normal got failed => exact .convert got failed
  · intro hit
    cases hit with
    | read failed => exact .thrown failed
    | convert got failed => exact .normal got failed

theorem unique (a : Stops ops h i e t) (b : Stops ops h i e' t') :
    e = e' ∧ t = t' := by
  have eq := Option.some.inj ((stop_iff.mpr a).symm.trans (stop_iff.mpr b))
  cases eq
  exact ⟨rfl,rfl⟩

theorem match_result (arg : Coerced ops h v (.normal s,u)) (bad : Stops ops u i e t) :
    RegExpMatches.Executed ops h (.object i) v (.throwValue e,t) := by
  refine Outcome.Follows.normal arg ?_
  cases bad with
  | read failed => exact .thrown failed
  | convert got failed => exact .normal got (.thrown failed)

theorem replace_result (render : Renderer S)
    (arg : Coerced ops h v (.normal s,u)) (ready : Prepared ops u r (.normal m,w))
    (bad : Stops ops w i e t) :
    RegExpReplace.Executed ops render h (.object i) v r (.throwValue e,t) := by
  refine Outcome.Follows.normal arg (.normal ready ?_)
  cases bad with
  | read failed => exact .thrown failed
  | convert got failed => exact .normal got (.thrown failed)

inductive Method where
  | matchMethod | replaceMethod
  deriving Lean.ToExpr

def start (ops : Ops S) (m : Method) (h : Heap S) (i : ObjectId) (v r : Value) :
    Option (Outcome S Text) := do
  let (.normal _,u) ← Strings.toText ops.exec.strings h v | none
  match m with
  | .matchMethod => stop ops u i
  | .replaceMethod =>
    let (.normal _,w) ← prepare ops u r | none
    stop ops w i

def Executed (ops : Ops S) (m : Method) (h : Heap S) (i : ObjectId) (v r : Value)
    (e : Value) (t : Heap S) :=
  ∃ s u, Coerced ops h v (.normal s,u) ∧
    match m with
    | .matchMethod => Stops ops u i e t ∧
        RegExpMatches.Executed ops h (.object i) v (.throwValue e,t)
    | .replaceMethod => ∃ mode w, Prepared ops u r (.normal mode,w) ∧ Stops ops w i e t ∧
        ∀ render, RegExpReplace.Executed ops render h (.object i) v r (.throwValue e,t)

theorem started (ok : start ops m h i v r = some (.throwValue e,t)) :
    Executed ops m h i v r e t := by
  obtain ⟨⟨c,u⟩,arg,more⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | typeError | throwValue => cases more
  | normal s =>
    have a : Coerced ops h v (.normal s,u) := Strings.coerce_iff.mp arg
    refine ⟨s,u,a,?_⟩
    cases m with
    | matchMethod =>
      have b := stop_iff.mp more
      exact ⟨b,match_result a b⟩
    | replaceMethod =>
      obtain ⟨⟨mode,w⟩,ready,done⟩ := Assign.bind_some_iff.mp more
      cases mode with
      | typeError | throwValue => cases done
      | normal k =>
        have b := RegExpReplace.prepare_iff.mp ready
        have c := stop_iff.mp done
        exact ⟨k,w,b,c,fun render => replace_result render a b c⟩

end JsProof.Objects.RegExpFlagError
