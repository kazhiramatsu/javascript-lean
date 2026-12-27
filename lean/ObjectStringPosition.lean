import ObjectStringPlan

/-! ArgList expressions have already been evaluated. These plans
govern the conversions performed by the called intrinsic itself.
They inspect only the first two arguments. A non-undefined end object
that converts to undefined must still pass through ToNumber. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings
open Values (Text Datum Number)

inductive Position where
  | one (m : Point)
  | span (m : Segment)
  deriving Repr, Lean.ToExpr, DecidableEq

def Position.name : Position → String
  | .one .atIndex => "at"
  | .one .charAt => "charAt"
  | .one .charCodeAt => "charCodeAt"
  | .one .codePointAt => "codePointAt"
  | .span .slice => "slice"
  | .span .substring => "substring"

def firstArg (args : List Value) : Value := args.head?.getD .undef

def endArg : List Value → Option Value
  | _ :: .primitive .undef :: _ => none
  | _ :: x :: _ => some x
  | _ => none

def Position.after (m : Position) (args : List Value) (s : Text) (n : Number) : Plan :=
  match m with
  | .one k => .done (k.answer s (ArraySearch.truncate n))
  | .span k =>
    let finish (last : Option Offset) := Plan.done (.text (k.answer s (ArraySearch.truncate n) last))
    match endArg args with
    | none => finish none
    | some v => .ask (.number v) (fun last => finish (some (ArraySearch.truncate last)))

def Position.plan (m : Position) (receiver : Value) (args : List Value) : Plan :=
  if nullish receiver then .typeError
  else .ask (.text receiver) fun s => .ask (.number (firstArg args)) (m.after args s)

def Position.run (m : Position) (ops : Ops S) (h : Heap S) (receiver : Value)
    (args : List Value) := (m.plan receiver args).run ops h

theorem require (m : Position) (ops : Ops S) (h : Heap S) (args : List Value) :
    m.run ops h .undef args = some ⟨.typeError,h,[]⟩ ∧
    m.run ops h (.primitive .null) args = some ⟨.typeError,h,[]⟩ := ⟨rfl,rfl⟩

theorem ignored (k : Point) (receiver x : Value) (rest : List Value) :
    (Position.one k).plan receiver (x :: rest) = (Position.one k).plan receiver [x] := rfl

theorem undefined_end (k : Segment) (receiver x : Value) (rest : List Value) :
    (Position.span k).plan receiver (x :: .undef :: rest) = (Position.span k).plan receiver [x] := rfl

variable {ops : Ops S} {h t u final : Heap S} {x e v : Value} {s : Text} {n last : Number}

theorem receiver_throws (m : Position) (args : List Value) (ok : nullish x = false)
    (failed : toText ops h x = some (.throwValue e,t)) :
    m.run ops h x args = some ⟨.throwValue e,t,[.text x (.throwValue e)]⟩ := by
  rw [Position.run,Position.plan,ok]
  exact (Executes.thrown (r:=.text x) (coerce_iff.mp failed)).run

theorem receiver_error (m : Position) (args : List Value) (ok : nullish x = false)
    (failed : toText ops h x = some (.typeError,t)) :
    m.run ops h x args = some ⟨.typeError,t,[.text x .typeError]⟩ := by
  rw [Position.run,Position.plan,ok]
  exact (Executes.failed (r:=.text x) (coerce_iff.mp failed)).run

theorem start_throws (m : Position) (args : List Value) (ok : nullish x = false)
    (converted : toText ops h x = some (.normal s,t))
    (failed : toNumber ops t (firstArg args) = some (.throwValue e,u)) :
    m.run ops h x args = some ⟨.throwValue e,u,
      [.text x (.normal s),.number (firstArg args) (.throwValue e)]⟩ := by
  rw [Position.run,Position.plan,ite_eq_right (Bool.eq_false_iff.mp ok)]
  simp only [Request.invoke,converted,Plan.run,failed,Option.map_some]
  rfl

theorem start_error (m : Position) (args : List Value) (ok : nullish x = false)
    (converted : toText ops h x = some (.normal s,t))
    (failed : toNumber ops t (firstArg args) = some (.typeError,u)) :
    m.run ops h x args = some ⟨.typeError,u,
      [.text x (.normal s),.number (firstArg args) .typeError]⟩ := by
  rw [Position.run,Position.plan,ite_eq_right (Bool.eq_false_iff.mp ok)]
  simp only [Request.invoke,converted,Plan.run,failed,Option.map_some]
  rfl

theorem end_throws (m : Segment) (args : List Value) (ok : nullish x = false)
    (converted : toText ops h x = some (.normal s,t))
    (start : toNumber ops t (firstArg args) = some (.normal n,u)) (present : endArg args = some v)
    (failed : toNumber ops u v = some (.throwValue e,final)) :
    (Position.span m).run ops h x args = some ⟨.throwValue e,final,
      [.text x (.normal s),.number (firstArg args) (.normal n),.number v (.throwValue e)]⟩ := by
  rw [Position.run,Position.plan,ite_eq_right (Bool.eq_false_iff.mp ok)]
  simp only [Request.invoke,converted,Plan.run,start,Position.after,present,failed,Option.map_some]
  rfl

theorem end_error (m : Segment) (args : List Value) (ok : nullish x = false)
    (converted : toText ops h x = some (.normal s,t))
    (start : toNumber ops t (firstArg args) = some (.normal n,u)) (present : endArg args = some v)
    (failed : toNumber ops u v = some (.typeError,final)) :
    (Position.span m).run ops h x args = some ⟨.typeError,final,
      [.text x (.normal s),.number (firstArg args) (.normal n),.number v .typeError]⟩ := by
  rw [Position.run,Position.plan,ite_eq_right (Bool.eq_false_iff.mp ok)]
  simp only [Request.invoke,converted,Plan.run,start,Position.after,present,failed,Option.map_some]
  rfl

end JsProof.Objects.Strings
