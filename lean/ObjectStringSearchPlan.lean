import ObjectStringSearch

/-! RequireObjectCoercible and ToString(this) precede any access to
@@match. Three predicates use IsRegExp, while both index operations
go directly to ToString(searchString). Position conversion comes last,
including for an empty pattern. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Search
open Values (Text Number Datum)

def secondArg : List Value → Value
  | _ :: x :: _ => x
  | _ => .undef

def skip : Search → Value → Option Number
  | .endsWith,.primitive .undef => some .posInfinity
  | .startsWith,.primitive .undef => some .posZero
  | _,_ => none

def position (m : Search) (s q : Text) (p : Value) : Plan :=
  let finish (n : Number) := Plan.done (m.answer s q n)
  match m.skip p with
  | some n => finish n
  | none => .ask (.number p) finish

def query (m : Search) (s : Text) (v p : Value) : Plan :=
  .ask (.text v) (fun q => m.position s q p)

def probe (m : Search) (v p : Value) (s : Text) : Plan :=
  if m.guarded then .ask (.regexp v) fun yes => if yes then .typeError else m.query s v p
  else m.query s v p

def plan (m : Search) (receiver : Value) (args : List Value) : Plan :=
  if nullish receiver then .typeError
  else .ask (.text receiver) (m.probe (firstArg args) (secondArg args))

def run (m : Search) (ops : Ops S) (h : Heap S) (receiver : Value) (args : List Value) :=
  (m.plan receiver args).run ops h

theorem require (m : Search) (ops : Ops S) (h : Heap S) (args : List Value) :
    m.run ops h .undef args = some ⟨.typeError,h,[]⟩ ∧
    m.run ops h (.primitive .null) args = some ⟨.typeError,h,[]⟩ := ⟨rfl,rfl⟩

theorem ignored (m : Search) (x v p : Value) (extra : List Value) :
    m.plan x (v :: p :: extra) = m.plan x [v,p] := rfl

theorem skip_ends (s q : Text) : position .endsWith s q .undef =
    .done (.flag (ending s q s.length)) := rfl

theorem skip_starts (s q : Text) : position .startsWith s q .undef =
    .done (.flag (Occurrence.test s q 0)) := by
  change Plan.done (.flag (Occurrence.test s q (clamp s .posZero))) = _
  rw [clamp,ArraySearch.trunc_special.2.1,ArrayEdit.clamp,Nat.min_eq_right (Nat.zero_le _)]

variable {ops : Ops S} {h t u : Heap S} {x e v p : Value} {s q : Text} {m : Search}

theorem bad_receiver (m : Search) (args : List Value) (ok : nullish x = false)
    (failed : toText ops h x = some (.throwValue e,t)) :
    m.run ops h x args = some ⟨.throwValue e,t,[.text x (.throwValue e)]⟩ := by
  rw [run,plan,ok]
  exact (Executes.thrown (r:=.text x) (coerce_iff.mp failed)).run

theorem bad_regexp (guarded : m.guarded = true) (ok : nullish x = false)
    (first : toText ops h x = some (.normal s,t))
    (failed : ops.isRegExp t v = some (.throwValue e,u)) :
    m.run ops h x [v,p] = some ⟨.throwValue e,u,
      [.text x (.normal s),.regexp v (.throwValue e)]⟩ := by
  rw [run,plan,ite_eq_right (Bool.eq_false_iff.mp ok)]
  simp only [Plan.run,Request.invoke,first,firstArg,secondArg,probe,guarded,ite_true,List.head?_cons,
    Option.getD_some,failed,Option.map_some]
  rfl

theorem reject_regexp (guarded : m.guarded = true) (ok : nullish x = false)
    (first : toText ops h x = some (.normal s,t))
    (positive : ops.isRegExp t v = some (.normal true,u)) :
    m.run ops h x [v,p] = some ⟨.typeError,u,
      [.text x (.normal s),.regexp v (.normal true)]⟩ := by
  rw [run,plan,ite_eq_right (Bool.eq_false_iff.mp ok)]
  simp only [Plan.run,Request.invoke,first,firstArg,secondArg,probe,guarded,ite_true,List.head?_cons,
    Option.getD_some,positive,Option.map_some]
  rfl

theorem indices_skip_regexp (s : Text) (v p : Value) :
    probe .indexOf v p s = query .indexOf s v p ∧
    probe .lastIndexOf v p s = query .lastIndexOf s v p := ⟨rfl,rfl⟩

theorem query_throws (m : Search) (s : Text) (p : Value)
    (failed : toText ops h v = some (.throwValue e,t)) :
    (m.query s v p).run ops h = some ⟨.throwValue e,t,[.text v (.throwValue e)]⟩ :=
  (Executes.thrown (r:=.text v) (coerce_iff.mp failed)).run

theorem position_throws (need : m.skip p = none) (s q : Text)
    (failed : toNumber ops h p = some (.throwValue e,t)) :
    (m.position s q p).run ops h = some ⟨.throwValue e,t,[.number p (.throwValue e)]⟩ := by
  rw [position];simp only [need]
  exact (Executes.thrown (r:=.number p) (coerce_iff.mp failed)).run

end JsProof.Objects.Strings.Search
