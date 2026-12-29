import Test262TemporalTableMonthRead

/-!
Calendar-year tables have numeric initializer values but produce string
keys. The optional diagnostic interpolates that string as-is. A missing
semicolon after the literal needs a line break before the next for.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TemporalTable.Years
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open Values
open TemporalLex (Reader Tokens take)
open TemporalYear.Parser (unsigned)

structure Row where
  year : Nat
  days : Nat
  deriving Lean.ToExpr

def Row.value (a : Row) := ArrayCallback.indexValue a.days

structure Program where
  calendar : Series
  kind : CalendarYear.Kind
  rows : List Row
  message : Bool
  deriving Lean.ToExpr

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    match c,cs with
    | '`','d'::'a'::'y'::'s'::' '::'i'::'n'::' '::'y'::'e'::'a'::'r'::' '::'$'::'{'::'y'::'e'::'a'::'r'::'}'::'`'::tail =>
      return ⟨.js (.word "#yearLabel"),line⟩ :: (← scan fuel false tail)
    | _,_ =>
      let (p,t) ← Runtime.Lex.read false line c cs
      match p with
      | .space next => scan fuel next t
      | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported year table token"

def row : Reader Row := fun ts => do
  let (y,t) ← unsigned ts
  let (days,t) ← unsigned (← take [.colon] t)
  return (⟨y,days⟩,t)

def parse (ts : Tokens) : Option Program := do
  let (c,none,t) ← TemporalYear.Parser.source ts | none
  guard (!c.compact)
  let t ← take [.word "const",.word "sampleData",.eq,.lc] t
  let (a,t) ← row t
  let (xs,t) ← afterRow row 128 t
  let t ← TemporalYear.Parser.endArray t
  let t ← take [.word "for",.lp,.word "var",.lb,.word "year",.comma,.word "days",
    .rb,.word "of",.word "Object",.dot,.word "entries",.lp,.word "sampleData",.rp,.rp,.lc] t
  let (k,t) ← TemporalYear.Parser.construct false t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "date",.dot,
    .word "daysInYear",.comma,.word "days"] t
  let label := take [.comma,.word "#yearLabel"] t
  let [] ← take [.rp,.semi,.rc] (label.getD t) | none
  return ⟨c,k,a::xs,label.isSome⟩

def Program.target (p : Program) :=
  TemporalBuiltin.Target.method p.kind.family.name false "from"

def Program.known (p : Program) := p.target.admitted &&
  TemporalGetter.registered "daysInYear" (TemporalAPI.getters p.kind.family.name)

def Program.checkRow (p : Program) (a : Row) :=
  p.calendar.valid p.kind a.year &&
    decide (a.days ≤ 2^53 ∧ Series.read p.calendar a.year .days = .num a.days)

def Program.check (p : Program) :=
  p.known && (!p.calendar.compact && (decide (0 < p.rows.length ∧ p.rows.length ≤ Arrays.maxLength) &&
    (Enumerate.Indexed.increasing Row.year 0 p.rows && p.rows.all p.checkRow)))

structure Valid (p : Program) : Prop where
  listed : p.target.Listed
  getter : "daysInYear" ∈ TemporalAPI.getters p.kind.family.name
  written : p.calendar.compact = false
  nonempty : 0 < p.rows.length
  small : p.rows.length ≤ Arrays.maxLength
  order : Enumerate.Indexed.increasing Row.year 0 p.rows = true
  each : ∀ a ∈ p.rows, p.calendar.valid p.kind a.year = true ∧
    a.days ≤ 2^53 ∧ Series.read p.calendar a.year .days = .num a.days

theorem valid {p : Program} (h : p.check = true) : Valid p := by
  simp only [Program.check,Program.known,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨target,getter⟩,clock,⟨pos,len⟩,order,each⟩ := h
  refine ⟨TemporalBuiltin.listed target,TemporalGetter.member getter,clock,pos,len,order,?_⟩
  intro a mem
  have ok := eachOfAll each a mem
  rw [Program.checkRow,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok

end JsProof.Test262.TemporalTable.Years
