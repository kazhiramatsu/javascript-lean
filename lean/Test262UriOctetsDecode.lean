import Test262UriOctetsPair

/-!
Tie the harness's hexadecimal helper, each UTF-8 decoder transition and each Number expression to the same UTF-16 argument list. The four-byte lemma intentionally extends beyond the fixture's conservative skip.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriOctets
open JsProof.Values JsProof.Objects
open JsProof.Test262.Compound.ArithmeticNumber (run)
open JsProof.Objects.Compound (Binary)
open UriBits (extract mask Extract)
open UriCodec (Mode escape Decodes)
open UriSurrogates (Make make_one make_two decoder)
open UriLiteral (Call)
open NumericSpaces (Steps)

open UriCodec (Pull Valid Starts prepend octet_escape)

def Formatted (b : Nat) :=
  DynamicUnary.int32 (.ofNat b) = .ofNat b ∧
    UriReject.helper b = some (escape b) ∧ Text.Valid (escape b)

theorem format (small : b < 256) : Formatted b := UriReject.format small

theorem small (next : cont c) : c < 256 := Nat.lt_trans next.2 (by decide)

theorem append (next : cont c) (tail : Pull n (x*64+(c-128)) s cp rest) :
    Pull (n+1) x (escape c ++ s) cp rest := .next (octet_escape (small next)) next tail

theorem one (next : cont c) : Pull 1 x (escape c) (extend x c) [] :=
  .next (octet_escape (small next)) next .done

theorem decoded (m : Mode) (byte : a < 256) (large : 128 ≤ a) (lead : Starts a l)
    (read : Pull l.more l.payload s cp []) (valid : Valid l cp)
    (tail : Text.Valid s) (short : (escape a ++ s).length ≤ 9007199254740991)
    (made : Make (Text.encode cp)) :
    Call (decoder m) (escape a ++ s) (.normal (Text.encode cp)) := by
  have input := Text.valid_append.mpr ⟨(format byte).2.2,tail⟩
  have ok : Decodes m (escape a ++ s) (prepend (Text.encode cp) (.normal [])) :=
    .escape (.unicode (octet_escape byte) large lead read valid) .done
  rw [prepend,List.append_nil] at ok
  exact UriSurrogates.decoded ⟨input,short⟩ made.valid ok

def Two (m : Mode) (a b : Nat) :=
  let cp := head .two a b
  Formatted b ∧ Exact (index2 a b) cp ∧
  Call (decoder m) (escape a ++ escape b) (.normal [cp]) ∧ Make [cp]

def Three (m : Mode) (a b c : Nat) :=
  let cp := extend (head .three a b) c
  Formatted c ∧ Exact (index3 a b c) cp ∧
  Call (decoder m) ((escape a ++ escape b) ++ escape c) (.normal [cp]) ∧ Make [cp]

def Four (m : Mode) (a b c d : Nat) :=
  let cp := extend (extend (head .four a b) c) d
  Formatted d ∧ Exact (index4 a b c d) cp ∧ SurrogatePair (index4 a b c d) cp ∧
  Call (decoder m) (((escape a ++ escape b) ++ escape c) ++ escape d)
    (.normal [highUnit cp,lowUnit cp])

theorem decoded2 (m : Mode) (ok : Live .two a b) : Two m a b := by
  have lo := Nat.le_trans (by decide : 128 ≤ 194) ok.lo
  have lead := Starts.two (Nat.le_trans (by decide : 192 ≤ 194) ok.lo) ok.hi
  have byte : a < 256 := Nat.lt_trans ok.hi (by decide)
  have good : Valid ⟨1,a-192,128⟩ (head .two a b) :=
    ⟨ok.bound.1,Nat.lt_trans ok.bound.2 (by decide),Or.inl (Nat.lt_trans ok.bound.2 (by decide))⟩
  have mini : head .two a b < 65536 := Nat.lt_trans ok.bound.2 (by decide)
  have form := format (small ok.next)
  have ready := make_one mini
  have eq : Text.encode (head .two a b) = [head .two a b] := by rw [Text.encode,ite_eq_left mini]
  have output := decoded m byte lo lead (one ok.next) good form.2.2
    (by exact (by decide : 6 ≤ 9007199254740991)) (eq.symm ▸ ready)
  exact ⟨form,indexed2 ok,eq ▸ output,ready⟩

theorem decoded3 (m : Mode) (ok : Live .three a b) (last : cont c) : Three m a b c := by
  have lo := Nat.le_trans (by decide : 128 ≤ 224) ok.lo
  have lead := Starts.three ok.lo ok.hi
  have byte : a < 256 := Nat.lt_trans ok.hi (by decide)
  obtain ⟨good,mini⟩ := range3 ok last
  have form := format (small last)
  have tail := Text.valid_append.mpr ⟨(format (small ok.next)).2.2,form.2.2⟩
  have ready := make_one mini
  have eq : Text.encode (extend (head .three a b) c) = [extend (head .three a b) c] := by
    rw [Text.encode,ite_eq_left mini]
  have output := decoded m byte lo lead (append ok.next (one last)) good tail
    (by exact (by decide : 9 ≤ 9007199254740991)) (eq.symm ▸ ready)
  exact ⟨form,indexed3 ok last,eq ▸ output,ready⟩

theorem decoded4 (m : Mode) (lower : 240 ≤ a) (upper : a < 245) (second : cont b)
    (third : cont c) (last : cont d) (lo : 65536 ≤ extend (extend (head .four a b) c) d)
    (hi : extend (extend (head .four a b) c) d < 0x110000) :
    Four m a b c d := by
  have lead := Starts.four lower (Nat.lt_trans upper (by decide))
  have form := format (small last)
  have tail := Text.valid_append.mpr ⟨(format (small second)).2.2,
    Text.valid_append.mpr ⟨(format (small third)).2.2,form.2.2⟩⟩
  have good : Valid ⟨3,a-240,65536⟩ (extend (extend (head .four a b) c) d) :=
    ⟨lo,hi,.inr (Nat.le_trans (by decide) lo)⟩
  have exact := indexed4 lower upper second third last hi
  have p := pair exact lo hi
  have output := decoded m (Nat.lt_trans upper (by decide))
    (Nat.le_trans (by decide) lower) lead (append second (append third (one last))) good tail
    (by exact (by decide : 12 ≤ 9007199254740991)) (p.order.symm ▸ p.make)
  exact ⟨form,exact,p,p.order ▸ output⟩

end JsProof.Test262.UriOctets
