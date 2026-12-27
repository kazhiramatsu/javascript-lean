import Test262BinaryBlock

/-!
A checkpoint has to preserve the *same* initial and final store.
It consumes neither extra bytes nor extra tokens, for any continuation
with the actual next lookahead. The composed claim is BinaryScript.Pass.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)
open ObjectBox (World State)

namespace Block
open JsProof.Test262.Runtime (Input Token)

structure Frame where
  text : String
  ticks : Nat
  count : Nat
  first : Token
  after : Bool
  deriving Lean.ToExpr

def extend : Option Token → Tokens → Tokens
  | none,_ => []
  | some t,ts => t :: ts

theorem restored (ts : Tokens) : extend ts.head? ts.tail = ts := by cases ts <;> rfl

abbrev Output := Token × Bool × Input × Tokens × World × Bool × World

/-- The count is a proposal. An incorrect count either fails or changes
the returned tail, which is checked separately for each piece. -/
def Frame.execute (a : Frame) (s line : Bool) (input : Input) (tail : Tokens) :
    Option Output := do
  let (first::ts,after,rest) ← scan a.ticks line input | none
  let (p,remaining) ← extract s a.count ((first::ts) ++ tail)
  let final ← run s p ObjectBox.initial
  return (first,after,rest,remaining,start p,p.any Statement.assertion,final)

def Frame.result (a : Frame) (cs : Input) (ts : Tokens) : Output :=
  (a.first,a.after,cs,ts,ObjectBox.initial,true,ObjectBox.initial)

def Frame.Verified (a : Frame) (line : Bool) (next : Option Token) : Prop :=
  (fun s cs ts => a.execute s line (bytes a.text ++ cs) (extend next ts)) =
  (fun _ cs ts => some (a.result cs (extend next ts)))

def Complete (line : Bool) (head : Option Token) (suffix : String) : Prop :=
  ∀ s, ∃ ts p, Lex.Scanned line (bytes suffix) ts ∧ ts.head? = head ∧
    Parsed s ts p ∧ start p = ObjectBox.initial ∧
    Runs s p ObjectBox.initial ObjectBox.initial ∧
    (head = none ∨ p.any Statement.assertion = true)

theorem empty (line : Bool) : Complete line none "" :=
  fun _ => ⟨[],[],.done _,rfl,.done,rfl,.done,.inl rfl⟩

theorem Frame.continueWith {a : Frame} (verify : a.Verified line next)
    (h : ts.head? = next) (s : Bool) (cs : Input) :
    a.execute s line (bytes a.text ++ cs) ts = some (a.result cs ts) := by
  have eq := congrFun (congrFun (congrFun verify s) cs) ts.tail
  rw [← h,restored] at eq
  exact eq

theorem Frame.join {a : Frame} {text : String} (front : a.Verified line next)
    (back : Complete a.after next text) :
    Complete line (some a.first) (a.text ++ text) := by
  intro s
  obtain ⟨ts,q,scanned,head,parsed,initial,trace,_⟩ := back s
  have eq := continueWith front head s (bytes text)
  unfold execute at eq
  obtain ⟨⟨tokens,out,cs⟩,lex,eq⟩ := bind_some eq
  cases tokens with
  | nil => cases eq
  | cons t more =>
    obtain ⟨⟨p,rest⟩,read,eq⟩ := bind_some eq
    obtain ⟨last,ran,eq⟩ := bind_some eq
    change some (t,out,cs,rest,start p,p.any Statement.assertion,last) = some (a.result _ _) at eq
    unfold result at eq
    simp only [Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨ht,ho,hc,hr,has,seen,hl⟩ := eq
    subst t out cs rest last
    refine ⟨(a.first::more) ++ ts,p ++ q,?_,rfl,commands read parsed,?_,
      append (run_iff.mp ran) trace,.inr (assertion seen q)⟩
    · rw [bytes_append]
      exact combine lex scanned
    · unfold start at *
      rw [declare_append,has,initial]

theorem pass {raw header body : String} {first : Token}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (checked : Complete false (some first) body) (s : Bool) :
    BinaryScript.Pass s (script s raw) := by
  obtain ⟨ts,p,lex,_,read,init,trace,seen⟩ := checked s
  refine ⟨header,body,ts,p,congrArg (script s) bind,comment,lex,read,?_,
    ObjectBox.initial,?_⟩
  · exact seen.resolve_left (by intro h; cases h)
  · rw [init]; exact trace

end Block

end JsProof.Test262.BinaryScript
