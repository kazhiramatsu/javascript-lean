import Test262AnnexEscapeScalarValue

/-!
A homogeneous nonempty list of primitive calls. Every original argument form is interpreted independently of its expected string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEscapeScalar
open JsProof.Values (Text Datum Number)
open JsProof.Objects
open AnnexEscape (Native Call check check_iff deny)
open GeneratorMeta (V key num ascii unpack repack)

abbrev lex := Lex.lexAll

structure Row where
  argument : Argument
  expected : Text
  deriving Repr, Lean.ToExpr

structure Program where
  kind : Native
  first : Row
  rest : List Row
  deriving Repr, Lean.ToExpr

def operand : List Lex.Kind → Option (Argument × List Lex.Kind)
  | .rp :: ts => some (.omitted,ts)
  | .word "null" :: .rp :: ts => some (.null,ts)
  | .word "true" :: .rp :: ts => some (.flag true,ts)
  | .word "false" :: .rp :: ts => some (.flag false,ts)
  | .word "undefined" :: .rp :: ts => some (.undef,ts)
  | .word "NaN" :: .rp :: ts => some (.nan,ts)
  | .word "Number" :: .dot :: .word "POSITIVE_INFINITY" :: .rp :: ts => some (.pos,ts)
  | .word "Number" :: .dot :: .word "NEGATIVE_INFINITY" :: .rp :: ts => some (.neg,ts)
  | .decimal 0 :: .rp :: ts => some (.zero false,ts)
  | .sign true :: .decimal 0 :: .rp :: ts => some (.zero true,ts)
  | .decimal 1 :: .rp :: ts => some (.one,ts)
  | .bigint 1 :: .rp :: ts => some (.big false,ts)
  | .sign true :: .bigint 1 :: .rp :: ts => some (.big true,ts)
  | _ => none

def statement (k : Native) : List Lex.Kind → Option (Row × List Lex.Kind)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word n :: .lp :: ts => do
    guard (n = k.name)
    let (a,.comma :: .text expected :: .rp :: .semi :: tail) ← operand ts | none
    pure (⟨a,expected⟩,tail)
  | _ => none

def remaining (k : Native) : Nat → List Lex.Kind → Option (List Row)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,t::ts => do
    let (r,ts) ← statement k (t::ts)
    pure (r::(← remaining k n ts))

def read (k : Native) (ts : List Lex.Kind) : Option Program := do
  let (first,ts) ← statement k ts
  pure ⟨k,first,← remaining k 20 ts⟩

def parse (ts : Lex.Tokens) : Option Program :=
  let terms := ts.map Lex.Token.kind
  read .encode terms <|> read .decode terms

def Row.ok (k : Native) (r : Row) := check k r.argument.display r.expected
def approved (p : Program) := (p.first::p.rest).all (Row.ok p.kind)

structure Observed (k : Native) (r : Row) : Prop where
  resolve : Resolves r.argument
  first : r.argument.args.head?.getD .undef = .primitive r.argument.datum
  string : Strings.Coerced flat realm (r.argument.args.head?.getD .undef) .string
    codec.asText (.normal r.argument.display,realm)
  call : Call k r.argument.display r.expected

theorem observed_iff {r : Row} {k} : r.ok k = true ↔ Observed k r := by
  rw [Row.ok,check_iff]
  exact ⟨fun c => ⟨resolves _,argument _,coerced ..,c⟩,fun ok => ok.call⟩

theorem each {rs : List Row} {k} :
    rs.all (Row.ok k) = true ↔ ∀ r ∈ rs, Observed k r := by
  induction rs with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => rfl⟩
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true,observed_iff,ih]
    constructor
    · rintro ⟨first,rest⟩ x h
      cases h with
      | head => exact first
      | tail _ member => exact rest _ member
    · exact fun f => ⟨f r (.head _),fun x h => f x (.tail _ h)⟩

def Effects (p : Program) := ∀ r ∈ p.first::p.rest, Observed p.kind r
theorem approved_iff {p} : approved p = true ↔ Effects p := each

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lex strict effective ts ∧ parse ts = some p ∧ Effects p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨_,_,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,scan,source,e⟩ := ok
  exact ⟨ts,p,scan,source,approved_iff.mpr e⟩

end JsProof.Test262.AnnexEscapeScalar
