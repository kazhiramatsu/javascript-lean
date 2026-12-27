import Test262ComputedDecimal
import Test262RealmNames

/-!
A synchronous generator contains a computed-key program, followed
by a driver which sends only undefined and drains all suspensions.
Each computed key expression is a single yield with a numeric operand.
The explicit String form must apply exactly to that expression.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.YieldKeys
open Values Objects

abbrev Token := DecimalKeys.Token
abbrev Tokens := DecimalKeys.Tokens
abbrev lexAll := DecimalKeys.lexAll
abbrev Simple := WithComputed.Token
abbrev Plain := WithComputed.Tokens

theorem splitBind {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v :=
  DecimalKeys.splitBind ok

namespace Read

def take : List WithComputed.Kind → Tokens → Option Tokens
  | [],ts => some ts
  | k::ks,.plain t::ts => if k = t.kind then take ks ts else none
  | _,_ => none

def ident : Tokens → Option (String × Tokens)
  | .plain ⟨.word name,_⟩::rest => if Realm.available name then some (name,rest) else none
  | _ => none

def header (ts : Tokens) : Option (String × Tokens) := do
  let (name,tail) ← ident (← take [.word "function",.binary .multiply] ts)
  return (name,← take [.lp,.rp,.lc] tail)

-- Read the exact loop and invocation from right to left, retaining the
-- entire intervening generator body for the class or object parser.
def strip (name : String) (ts : Tokens) : Option Tokens := do
  let .strictEq _::tail ← take [.semi,.rp,.word "false"] ts.reverse | none
  let (it,tail) ← ident (← take [.word "done",.dot,.rp,.lp,.word "next",.dot] tail)
  guard (name != it)
  let tail ← take [.lp,.word "while",.semi,.rp,.lp,.word name,.assign,.word it,
    .word "var",.rc] tail
  return tail.reverse

def body (ts : Tokens) : Option Tokens := do
  let (name,tail) ← header ts
  strip name tail

def index (prior : Plain) (rest : Tokens) : Bool :=
  match DecimalKeys.place prior rest with
  | some .bracket | some .explicit => true
  | _ => false

structure Piece where
  token : Simple
  value : Option Nat
  rest : Tokens

def undefinedToken (line : Bool) : Simple := ⟨.word "undefined",line⟩

def piece (prior : Plain) (t : Simple) (ts : Tokens) : Option Piece :=
  if t.kind = .word "yield" then
    match ts with
    | .plain ⟨.natural n,false⟩::tail =>
      if index prior tail then some ⟨undefinedToken t.line,some n,tail⟩ else none
    | _ => none
  else some ⟨t,none,ts⟩

inductive ReadOne (prior : Plain) (t : Simple) (ts : Tokens) : Piece → Prop where
  | keep : t.kind ≠ .word "yield" → ReadOne prior t ts ⟨t,none,ts⟩
  | yielded : t.kind = .word "yield" → ts = .plain ⟨.natural n,false⟩::tail →
      index prior tail = true →
      ReadOne prior t ts ⟨undefinedToken t.line,some n,tail⟩

theorem one {prior t ts p} (ok : piece prior t ts = some p) : ReadOne prior t ts p := by
  unfold piece at ok
  split at ok
  · rename_i yes
    split at ok
    · split at ok
      · rename_i atKey
        cases ok
        exact .yielded yes rfl atKey
      · cases ok
    · cases ok
  · rename_i plain
    cases ok
    exact .keep plain

def lower (prior : Plain) : Nat → Tokens → Option (Plain × List Nat)
  | _,[] => some ([],[])
  | 0,_ => none
  | n+1,.plain t::ts => do
    let part ← piece prior t ts
    let (tail,emitted) ← lower (part.token::prior) n part.rest
    return (part.token::tail,part.value.toList ++ emitted)
  | _,_ => none

inductive Lowered : Plain → Tokens → Plain → List Nat → Prop where
  | done : Lowered prior [] [] []
  | next : ReadOne prior t ts part → Lowered (part.token::prior) part.rest tail emitted →
      Lowered prior (.plain t::ts) (part.token::tail) (part.value.toList ++ emitted)

theorem lowered {prior n ts tokens emitted} (ok : lower prior n ts = some (tokens,emitted)) :
    Lowered prior ts tokens emitted := by
  induction n generalizing prior ts tokens emitted with
  | zero =>
    cases ts with
    | nil => cases ok; exact .done
    | cons => cases ok
  | succ n ih =>
    cases ts with
    | nil => cases ok; exact .done
    | cons t ts =>
      cases t with
      | plain tok =>
        rw [lower] at ok
        obtain ⟨part,picked,ok⟩ := splitBind ok
        obtain ⟨⟨out,vals⟩,more,ok⟩ := splitBind ok
        cases ok
        exact .next (one picked) (ih more)
      | _ => cases ok

end Read

structure Program where
  source : WithComputed.Program
  yielded : List Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def key : WithComputed.Expression := .atom (.literal .undef)

def usesIndex (a : WithComputed.Assertion) : Bool :=
  a.before.isNone && match a.actual with
    | .access _ index _ _ => decide (index = key)
    | _ => false

def Program.valid (p : Program) : Bool :=
  decide (p.source.global = .empty) && !p.source.items.isEmpty && !p.source.statements.isEmpty &&
  p.source.items.all (fun i => decide (i.key = key)) && p.source.statements.all usesIndex &&
  decide (p.source.items.length + p.source.statements.length = p.yielded.length)

def parse (ts : Tokens) : Option Program := do
  let inside ← Read.body ts
  let (tokens,values) ← Read.lower [] (inside.length+1) inside
  let source ← WithComputed.parse tokens
  return ⟨source,values⟩

theorem parsed {ts p} (ok : parse ts = some p) :
    ∃ inside tokens, Read.body ts = some inside ∧ Read.Lowered [] inside tokens p.yielded ∧
      WithComputed.parse tokens = some p.source := by
  rw [parse] at ok
  obtain ⟨inside,driver,ok⟩ := splitBind ok
  obtain ⟨⟨tokens,values⟩,translation,ok⟩ := splitBind ok
  obtain ⟨source,script,ok⟩ := splitBind ok
  cases ok
  exact ⟨inside,tokens,driver,Read.lowered translation,script⟩
end JsProof.Test262.Classes.YieldKeys
