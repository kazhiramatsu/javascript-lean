import ObjectStringEntries
import Test262RegExpUnicodeMatch

/-! A nested read such as a capture followed by a string index
uses a temporary String exotic wrapper. Its own data descriptor
is sufficient, and no reference to the wrapper escapes. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeExec
open Objects
open Values (Text Datum)
open StringScripts (World getter wrapperPrototype)

def primitive (s : Text) := Objects.Value.primitive (.text s)
def base (s : Text) := StringIndex.base (wrapperPrototype (primitive s)) s

def property (s : Text) (k : Key) (expected : Datum) :=
  match Assign.wrapper wrapperPrototype (primitive s) with
  | some o =>
    match o.own k with
    | some (.data (.primitive d) _ _ _) => Harness.same d expected
    | _ => false
  | none => false

def Property (s : Text) (k : Key) (expected : Datum) :=
  ∃ o d w e c, Assign.wrapper wrapperPrototype (primitive s) = some o ∧
    StringIndex.own s (base s) k = some (.data (.primitive d) w e c) ∧
    Harness.same d expected = true ∧
    ∀ h : World, Get getter (h.allocate o).2 (h.allocate o).1 k (primitive s) 1
      (.normal (.primitive d),(h.allocate o).2)

theorem projected (ok : property s k expected = true) : Property s k expected := by
  unfold property at ok
  split at ok
  next o made =>
    split at ok
    next d w e c entry =>
      exact ⟨o,d,w,e,c,made,(StringIndex.wrapper made k).symm.trans entry,ok,
        fun h => ⟨_,.own (h.node_allocate o) entry,.data⟩⟩
    next => cases ok
  next => cases ok

def nested (h : World) (i : ObjectId) (entry field : Key) (expected : Datum) :=
  match StringMutation.read h i entry with
  | some (.primitive (.text s),_) => property s field expected
  | _ => false

def Nested (h : World) (i : ObjectId) (entry field : Key) (expected : Datum) :=
  ∃ s, Get getter h i entry (.object i) 3 (.normal (primitive s),h) ∧ Property s field expected

theorem nested_read (ok : nested h i entry field expected = true) :
    Nested h i entry field expected := by
  unfold nested at ok
  split at ok
  next s u hit =>
    have frame := RegExpExecReuse.preserved hit
    subst u
    exact ⟨s,StringMutation.read_iff.mp hit,projected ok⟩
  next => cases ok

end JsProof.Test262.RegExpUnicodeExec
