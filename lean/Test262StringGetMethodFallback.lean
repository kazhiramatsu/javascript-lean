import Test262StringGetMethodHooks
import Test262StringNullMatch
import ObjectStringSplit

/-! After the missing-method branch use the actual replacement, split
or first-match semantics. The harness compares arrays by indexed
elements. The expected match array also has three own field writes. -/
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.StringGetMethod
open Objects
open Objects.Iteration
open Objects.RegExpReceiver (Method)
open SpeciesMeta (Family World root base fnProto symbol sees seen)
open PrimitiveHome (key)
open Symbols (Constant)
open Values (Text Datum Number)
open Objects.Strings

structure Deep where
  first : Text
  index : Nat
  input : Text
  deriving Lean.ToExpr

def Deep.initial (e : Deep) := Arrays.build (some Family.array.proto) 1 [some (text e.first)]
def Deep.number (e : Deep) := Objects.Value.primitive (.number (.ofNat e.index))
def Deep.indexed (e : Deep) := e.initial.put (key "index") (.fresh e.number)
def Deep.received (e : Deep) := e.indexed.put (key "input") (.fresh (text e.input))
def Deep.array (e : Deep) := e.received.put (key "groups") (.fresh .undef)

def Deep.Formed (e : Deep) :=
  Arrays.literal (some Family.array.proto) [some (text e.first)] = some e.initial ∧
    Objects.Properties.Applied e.initial (key "index") (Objects.Properties.Fields.full (.fresh e.number)) e.indexed ∧
    Objects.Properties.Applied e.indexed (key "input") (Objects.Properties.Fields.full (.fresh (text e.input))) e.received ∧
    Objects.Properties.Applied e.received (key "groups") (Objects.Properties.Fields.full (.fresh .undef)) e.array ∧
    Arrays.lengthOf e.array = some (1,true) ∧
    e.array.own (Assign.indexKey 0) = some (.fresh (text e.first))

theorem Deep.formed (e : Deep) : e.Formed :=
  ⟨rfl,Objects.Properties.define_iff.mp rfl,Objects.Properties.define_iff.mp rfl,Objects.Properties.define_iff.mp rfl,
    rfl,rfl⟩

inductive Expected where
  | replaced (replacement outcome : Text)
  | position (n : Number)
  | parts (items : List Text)
  | deep (e : Deep)
  deriving Lean.ToExpr

def Expected.method : Expected → Method
  | .replaced .. => .replace
  | .position .. => .search
  | .parts .. => .split
  | .deep .. => .matching

def Expected.arg : Expected → Objects.Value
  | .replaced r _ => text r
  | _ => .undef

def firstCheck (s q : Text) (k : StringNullMatch.Kind) (x : StringNullMatch.Expected) :=
  match StringSplit.Parser.pattern q with
  | none => false
  | some p => StringNullMatch.observe k (FirstPattern.exec p s) x

def First (s q : Text) (k : StringNullMatch.Kind) (x : StringNullMatch.Expected) :=
  ∃ pat out, StringNullMatch.Ran k s q pat out ∧ StringNullMatch.Observed k out x

theorem first (small : allowed s = true) (well : allowed q = true)
    (ok : firstCheck s q k x = true) : First s q k x := by
  unfold firstCheck at ok
  split at ok
  next => cases ok
  next pat compile =>
    exact ⟨pat,_,StringNullMatch.ran _ small well compile,StringNullMatch.observed ok⟩

def compare (s q : Text) : Expected → Bool
  | .replaced r z => allowed r && allowed z && decide (Replacement.applyText .once s q r = z)
  | .position n => firstCheck s q .search (.offset n)
  | .parts xs => decide (Splitting.split s (some q) (Splitting.limit none) = xs)
  | .deep e => firstCheck s q .matching (.entry e.first)

def Compared (s q : Text) : Expected → Prop
  | .replaced r z => allowed r = true ∧ allowed z = true ∧ Replacement.Replaced .once s q r z
  | .position n => First s q .search (.offset n)
  | .parts xs => Splitting.Split s (some q) (Splitting.limit none) xs
  | .deep e => e.Formed ∧ First s q .matching (.entry e.first)

theorem compared (small : allowed s = true) (well : allowed q = true)
    (ok : compare s q x = true) : Compared s q x := by
  cases x with
  | replaced r z =>
    obtain ⟨pair,done⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨replacement,result⟩ := Bool.and_eq_true_iff.mp pair
    exact ⟨replacement,result,Replacement.apply_iff.mp (of_decide_eq_true done)⟩
  | position n => exact first small well ok
  | parts xs => exact Splitting.split_iff.mp (of_decide_eq_true ok)
  | deep e => exact ⟨e.formed,first small well ok⟩

end JsProof.Test262.StringGetMethod
