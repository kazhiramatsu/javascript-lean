import Test262EntrySequenceCode

/-! Allocate a new callable identity for each getter and callback.
Iterator and entry objects do not share an iteration protocol. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EntrySequence
open Objects
open Values (Text)
open Assign (indexKey)
open Keyed.Constructor (nextKey doneKey valueKey)

def make (h : Store) : Reply :=
  let i := h.nodes.length
  let iterator := empty.put nextKey (.fresh (.object (i+1)))
  let allocated := ((h.allocate iterator).2.allocate empty).2
  (.normal (.object i),{allocated with extra :=
    {(log h .opened).extra with iterator := some i,counter := 0}})

def finish (h : Store) (value : Option ObjectId) : Reply :=
  let result := empty.put doneKey (.fresh (.primitive (.flag value.isNone)))
  let item := match value with
    | none => result
    | some i => result.put valueKey (.fresh (.object i))
  (.normal (.object h.nodes.length),(h.allocate item).2)

def blocked (h : Store) (key value : Text) : Object :=
  let first := empty.put (indexKey 0) (.fresh (string key))
  let pair := first.put (indexKey 1) (.fresh (string value))
  pair.put token (.accessor (some (h.nodes.length + 1)) none true true)

def labeled (h : Store) : Object :=
  let first := empty.put (indexKey 0) (.accessor (some (h.nodes.length+1)) none true true)
  first.put (indexKey 1) (.accessor (some (h.nodes.length+2)) none true true)

def item (h : Store) : Form → Option Store
  | .array key value => do
    let obj ← Arrays.literal (some arrayProto) [some (string key),some (string value)]
    return (h.allocate obj).2
  | .fields key value => some (((h.allocate (blocked h key value)).2.allocate empty).2)
  | .labeled name =>
    let t := (((h.allocate (labeled h)).2.allocate empty).2.allocate empty).2
    some {t with extra := {t.extra with hooks := some ⟨h.nodes.length,name⟩}}

theorem entry_trap (h : Store) (key value : Text) :
    (blocked h key value).own token =
      some (.accessor (some (h.nodes.length+1)) none true true) := Object.own_put ..

theorem iterator_name : token ≠ Assign.lengthKey ∧ token.arrayIndex = none :=
  ⟨(by intro h;cases h),rfl⟩

-- The overwritten symbol is an own data property. This is the ordinary
-- branch of Array [[DefineOwnProperty]], with neither index nor length.
def never : Calls State := fun _ _ _ h => unsupported h

def replace (h : Store) : Option Store := do
  let (f,t) := h.allocate empty
  let (.normal true,u) ← set never t arrayProto token (.object f) (.object arrayProto)
    t.nodes.length | none
  return u

theorem replaced (ok : replace h = some t) :
    Set never (h.allocate empty).2 arrayProto token (.object h.nodes.length)
      (.object arrayProto) (h.allocate empty).2.nodes.length (.normal true,t) := by
  obtain ⟨⟨exit,u⟩,ran,done⟩ := Assign.bind_some_iff.mp ok
  cases exit with
  | throwValue _ | typeError => cases done
  | normal b =>
    cases b with
    | false => cases done
    | true => cases done;exact set_iff.mpr ran

end JsProof.Test262.EntrySequence
