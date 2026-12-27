import Test262BinaryFrame

/-!
Only scanning and parsing are split. Reconstruct one program before
instantiating any declarations. In particular, statements can close over
functions that occur in another piece and mutate the same store. Each
piece is checked against an arbitrary suffix with the actual lookahead.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BinaryScript.Sequence
open JsProof.Test262.Runtime (Token Input)
open Block

structure Part extends Frame where
  program : Program
  deriving Lean.ToExpr

abbrev Output := Token × Bool × Input × Program × Tokens

def Part.read (a : Part) (s line : Bool) (input : Input) (tail : Tokens) :
    Option Output := do
  let (first::ts,after,rest) ← scan a.ticks line input | none
  let (p,remaining) ← extract s a.count ((first::ts) ++ tail)
  return (first,after,rest,p,remaining)

def Part.Verified (a : Part) (line : Bool) (next : Option Token) (s : Bool) : Prop :=
  (fun cs ts => a.read s line (bytes a.text ++ cs) (extend next ts)) =
  (fun cs ts => some (a.first,a.after,cs,a.program,extend next ts))

def Complete (line : Bool) (head : Option Token) (text : String) (p : Program) : Prop :=
  ∀ s, ∃ ts, Lex.Scanned line (bytes text) ts ∧ ts.head? = head ∧ Parsed s ts p

theorem empty (line : Bool) : Complete line none "" [] :=
  fun _ => ⟨[],.done _,rfl,.done⟩

theorem Part.join {a : Part} {text : String} {q : Program}
    (sloppy : a.Verified line next false) (strict : a.Verified line next true)
    (back : Complete a.after next text q) :
    Complete line (some a.first) (a.text ++ text) (a.program ++ q) := by
  intro s
  obtain ⟨ts,scanned,head,parsed⟩ := back s
  have front : a.Verified line next s := by
    cases s
    · exact sloppy
    · exact strict
  have eq := congrFun (congrFun front (bytes text)) ts.tail
  rw [← head,restored] at eq
  unfold read at eq
  obtain ⟨⟨tokens,out,cs⟩,lex,eq⟩ := bind_some eq
  cases tokens with
  | nil => cases eq
  | cons t more =>
    obtain ⟨⟨p,rest⟩,read,eq⟩ := bind_some eq
    change some (t,out,cs,p,rest) = some (a.first,a.after,bytes text,a.program,ts) at eq
    simp only [Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨ht,ho,hc,hp,hr⟩ := eq
    subst t out cs p rest
    refine ⟨(a.first::more) ++ ts,?_,rfl,commands read parsed⟩
    rw [bytes_append]
    exact combine lex scanned

theorem pass {raw header body : String} {first : Token} {p : Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (parsed : Complete false (some first) body p)
    (sloppy : check false p = true) (strict : check true p = true) (s : Bool) :
    BinaryScript.Pass s (script s raw) := by
  obtain ⟨ts,lex,_,read⟩ := parsed s
  refine ⟨header,body,ts,p,congrArg (script s) bind,comment,lex,read,check_iff.mp ?_⟩
  cases s
  · exact sloppy
  · exact strict

end JsProof.Test262.BinaryScript.Sequence
