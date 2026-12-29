import Test262TypedViewDefine
import ObjectExoticPrimitive

/-! ToPropertyKey with an own toString function that resizes the
buffer. The ordinary fallback is reached only after checking the
well-known symbol. A successful call updates the buffer before
converting the return value to its canonical index spelling. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.TypedViewKey
open Objects Values Conversion
open Resizable (Block Resize)
open TypedArrays (Element)
open TypedArrayIndex (Classified)

def realm (b : Block) : Heap Block :=
  ⟨[{}, {prototype := some 0,properties := [(toStringKey,.fresh (.object 2))]}, {}],b⟩

def runArrow (n i : Nat) (h : Heap Block) : Objects.Value → Objects.Value →
    List Objects.Value → Option (Outcome Block Objects.Value)
  | .object 2,.object 1,[] =>
    match Resizable.resize 0 h.extra n true with
    | (true,c) => some (.normal (.primitive (.number (.ofNat i))),{h with extra:=c})
    | _ => none
  | _,_,_ => none

def ops (n i : Nat) : Operations Block where
  get h id k := Objects.get (fun _ _ _ t => (.typeError,t)) h id k (.object id) h.nodes.length
  callable _ v := decide (v = .object 2)
  call := runArrow n i

def toKey (n i : Nat) (b : Block) : Option (Outcome Block Key) := do
  let (.normal (.primitive (.number v)),t) ← Exotic.run (ops n i) 0 (realm b)
    (some .string) (.object 1) | none
  return (.normal (.string (← NumberText.render v)),t)

theorem rendered {s n} (tag : Classified (.string s) (.numeric n))
    (sign : n ≠ .negZero) : NumberText.render n = some s := by
  cases tag with
  | minus => exact False.elim (sign rfl)
  | exact _ _ done => exact done

theorem key {i} (small : i < 10) :
    NumberText.render (.ofNat i) = some ((Nat.toDigits 10 i).map Char.toNat) := by
  have sign := (of_decide_eq_true (TypedSearch.checked i small)).2.2
  exact rendered (TypedSearch.key_proof small).canonical sign

variable {n i : Nat} {b c : Block}

theorem primitive (effect : Resize 0 b n true (true,c)) (i : Nat) :
    Exotic.Converts (ops n i) 0 (realm b) (some .string) (.object 1)
      (.normal (.primitive (.number (.ofNat i))),realm c) := by
  have run : runArrow n i (realm b) (.object 2) (.object 1) [] =
      some (.normal (.primitive (.number (.ofNat i))),realm c) := by
    rw [runArrow]
    dsimp only [realm]
    rw [Resizable.resize_iff.mpr effect]
  exact Exotic.FromObject.fallback (method:=.undef) (t:=realm b) rfl rfl
    (.immediate (.called (v:=.object 2) (t:=realm b)
      (out:=(.normal (.primitive (.number (.ofNat i))),realm c)) rfl rfl run))

theorem ordered (effect : Resize 0 b n true (true,c)) (small : i < 10) :
    toKey n i b = some (.normal (Assign.indexKey i),realm c) := by
  unfold toKey
  rw [Exotic.run_iff.mpr (primitive effect i)]
  dsimp only [Bind.bind,Option.bind]
  rw [key small]; rfl

end JsProof.Test262.TypedViewKey
