import ObjectIntlLocaleLikelyCall
import ObjectArraySortOrder

/-!
The two literal patterns in the grandfathered-tag loop. ASCII /i is
sufficient here. The first alternative is anchored only at the start and
the second only at the end. For the replacing pattern, find the earliest
hyphen starting a maximal variant suffix, retaining the empty split field.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleLegacy
open Values (Text)
open Options (ascii)
open Language (alphaNum digit lower variant)

def predicate (s : Text) :=
  let w := s.map lower
  (decide (5 ≤ w.length) && (w.take 5).all alphaNum) ||
    (match w.drop (w.length-4) with
     | [a,b,c,d] => Language.digit a && alphaNum b && alphaNum c && alphaNum d
     | _ => false)

def split : Text → List Text
  | [] => [[]]
  | 45::rest => [] :: split rest
  | c::rest =>
    match split rest with
    | [] => [[c]]
    | a::as => (c::a)::as

def join : List Text → Text
  | [] => []
  | [x] => x
  | x::xs => x ++ (45 :: join xs)

def separate : List Text → List Text × List Text
  | [] => ([],[])
  | [x] => ([x],[])
  | x::y::ys =>
    if variant (x.map lower) then
      let (head,tail) := separate (y::ys)
      (head,tail ++ [x])
    else (x::y::ys,[])

def insert (x : Text) : List Text → List Text
  | [] => [x]
  | y::ys => if ArraySort.lex x y then x::y::ys else y::insert x ys

def stable : List Text → List Text
  | [] => []
  | x::xs => insert x (stable xs)

def rewriteTail (s : Text) :=
  let (rest,matched) := separate (split s).reverse
  if matched.isEmpty then s
  else join rest.reverse ++ join (stable ([]::matched))

def actual (base extra : Text) :=
  let combined := base ++ (45::extra)
  if predicate extra then rewriteTail combined else combined

def priv := ascii "-x-0"
def strip (s : Text) := s.take (s.length - priv.length)

theorem private_removed (xs : Text) : strip (xs ++ priv) = xs := by
  rw [strip,List.length_append,Nat.add_sub_cancel,List.take_left]

theorem unchanged {xs extra : Text} (inert : predicate extra = false) :
    actual xs extra = xs ++ (45::extra) := by rw [actual,inert];rfl

theorem lone (left : Text) (w : Text)
    (splitAt : separate (split (left ++ (45::w))).reverse = ((split left).reverse,[w]))
    (linear : join (split left) = left) : actual left w = left ++ (45::w) := by
  rw [actual]
  cases predicate w with
  | false => rfl
  | true =>
    change rewriteTail _ = _
    rw [rewriteTail,splitAt]
    have order : stable [[],w] = [[],w] := rfl
    dsimp only
    rw [List.reverse_reverse,linear,order]; rfl

end JsProof.Objects.Intl.LocaleLegacy
