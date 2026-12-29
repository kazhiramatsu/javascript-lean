import Test262TypedLocaleResizeFrame

/-!
Reduce each ordered step to a current Get and optional Invoke. The saved
operation returns the text for the primitive value already read. Resize
is visible at the next Get and never invalidates the current receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open TypedArrays.Locale (Ran from_pieces)
open ArrayJoin (render Picks)
open TypedLocaleFormat.Literal (ReadsSeparator reads textValue)
open IteratorResizeCallback (emitted atIndex cells concrete projected)
open Resizable (Block)

def frame (seen : Nat) : Heap Nat := ⟨[],seen⟩

def fetch (p : Plan) (e : Element) (le : Bool) (b : Block)
    (h : Heap Nat) (id : ObjectId) (k : Key) : Option (Outcome Nat V) := do
  guard (id = owner)
  let i ← k.arrayIndex
  return (.normal ((concrete p.region e le (p.physical e b h.extra) i).getD .undef),h)

def ops (p : Plan) (e : Element) (le : Bool) (b : Block)
    (locale : Locale) : TypedArrays.Locale.Ops Nat where
  base := {
    box _ _ := none
    get := fetch p e le b
    has _ _ _ := none
    convert _ _ := none }
  invoke h v _ := some (.normal (textValue (locale.format v)),frame (h.extra+1))
  text h v := do
    let .primitive (.text xs) := v | none
    return (.normal xs,h)

def value (big : Bool) (x : Cell) := (x.map (emitted big)).getD .undef

def advance (seen : Nat) : Cell → Nat
  | none => seen
  | some _ => seen+1

def written (seen : Nat) : Expected → Nat
  | [] => seen
  | x::xs => written (advance seen x) xs

def small : Cell → Bool
  | none => true
  | some n => decide (n < 11)

def checkCells (p : Plan) (i seen : Nat) : Expected → Bool
  | [] => true
  | x::xs => i < 8 && decide (inspect p i seen = x) && small x &&
      checkCells p (i+1) (advance seen x) xs

variable {p : Plan} {e : Element} {le : Bool} {b : Block}
  {i seen : Nat} {x : Cell} {xs : Expected} {locale : Locale}

theorem get_at (image : Image e le p.initial b) (ready : p.ready) (size : i < 8)
    (eq : inspect p i seen = x) :
    (ops p e le b locale).base.get (frame seen) owner (Assign.indexKey i) =
      some (.normal (value (format e).big x),frame seen) := by
  change fetch p e le b (frame seen) owner _ = _
  rw [fetch, Arrays.indexKey_parses (Nat.lt_of_lt_of_le size (show 8 ≤ Arrays.maxLength by decide))]
  change (some (.normal ((concrete p.region e le (p.physical e b seen) i).getD .undef),frame seen) : Option (Outcome Nat V)) = _
  rw [value_at image ready,eq]
  rfl

theorem text_at (agrees : Agrees locale) (within : small x = true)
    (args : List V) (seen : Nat) :
    ArrayJoin.element ((ops p e le b locale).adapt args) (frame seen) (value (format e).big x) =
      some (.normal (plain x),frame (advance seen x)) := by
  cases x with
  | none => rfl
  | some n =>
    have eq := agrees (format e).big n (of_decide_eq_true within)
    change ArrayJoin.element _ _ (emitted (format e).big n) = _
    have numeric : ∀ big, ArrayJoin.element ((ops p e le b locale).adapt args)
        (frame seen) (emitted big n) = some (.normal (locale.format (emitted big n)),frame (seen+1)) :=
      by intro big;cases big <;> rfl
    rw [numeric,eq]
    rfl

theorem picks (image : Image e le p.initial b) (ready : p.ready) (agrees : Agrees locale)
    (ok : checkCells p i seen xs = true) (args : List V) :
    Picks ((ops p e le b locale).adapt args) owner (frame seen) i
      (xs.map plain) (frame (written seen xs)) := by
  induction xs generalizing i seen with
  | nil => exact .done
  | cons x rest ih =>
    rw [checkCells,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨size,atCell⟩,within⟩,next⟩ := ok
    exact .more (v:=value (format e).big x) (t:=frame seen) (u:=frame (advance seen x))
      (get_at (locale:=locale) image ready (of_decide_eq_true size) (of_decide_eq_true atCell))
      (text_at agrees within args seen) (ih next)

theorem expected (locale : Locale) (ok : checkCells p i seen xs = true)
    (count : xs.length ≤ 8) : ExpectedResult locale xs := by
  refine ⟨reads locale.valid.2,?_,joined _ _,room locale count⟩
  clear count
  induction xs generalizing i seen with
  | nil => intro x hit;cases hit
  | cons x xs ih =>
    rw [checkCells,Bool.and_eq_true,Bool.and_eq_true] at ok
    intro v mem
    cases mem with
    | head =>
      cases x with
      | none => trivial
      | some n => exact digits n (of_decide_eq_true ok.1.2)
    | tail _ h => exact ih ok.2 _ h
end JsProof.Test262.TypedLocaleResize
