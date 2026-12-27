import Test262PrimitiveDescriptorProbe

/-! A direct observation or an observation saved to a single fresh var.
The getter argument is either a named binding or its prototype object.
Compare its actual ordinary prototype to a resolved intrinsic or null. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.PrimitiveProto
open PrimitiveSurface
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)

abbrev lexAll := DataViewNumericScan.lexAll
inductive Program where
  | query (q : Query)
  | property (s : Site) (expected : PrimitiveDescriptor.Expected)
  deriving Repr, Lean.ToExpr

def check : Program → Bool
  | .query q => q.check
  | .property s e => s.supported && e.check s

def Verified : Program → Prop
  | .query q => Observed q
  | .property s e => Bound s.path ∧ Reads s.path.heap s.path.id s.field.key s.value ∧
      PrimitiveDescriptor.Expected.Holds s e

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  cases p with
  | query => exact observed ok
  | property s e =>
    rw [check,Bool.and_eq_true] at ok
    exact ⟨supported_bound ok.1,current_value ok.1,PrimitiveDescriptor.expected ok.2⟩

def path : Reader Path
  | .word idn :: .dot :: .word "prototype" :: xs => do
    let x ← entry idn
    guard (!x.singleton)
    return (⟨x,true⟩,xs)
  | .word idn :: xs => do return (⟨← entry idn,false⟩,xs)
  | _ => none

def argument : Reader Path
  | .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: xs => do
    let (p,.rp :: tail) ← path xs | none
    return (p,tail)
  | _ => none

def assertion : Reader Path
  | .word "var" :: .word binding :: .gt :: xs => do
    guard (Realm.scriptIdentifier binding)
    let (p,.semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word actual :: rest) ← argument xs | none
    guard (actual = binding)
    return (p,rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => argument xs
  | _ => none

def right : Reader Parent
  | .word "null" :: xs => some (.null,xs)
  | .word "Function" :: .dot :: .word "prototype" :: xs => some (.function,xs)
  | .word "Object" :: .dot :: .word "prototype" :: xs => some (.object,xs)
  | .word "Error" :: .dot :: .word "prototype" :: xs => some (.errorPrototype,xs)
  | .word "Error" :: xs => some (.error,xs)
  | _ => none

def constructorRead : Tokens → Option Program
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (p,.dot :: .word "constructor" :: .comma :: .word idn :: tail) ← path xs | none
    let [] ← close none tail | none
    let site : Site := ⟨p,.constructorName⟩
    guard site.supported
    return .property site (.reference (← entry idn))
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  let items := ts.map (·.kind)
  if let some p := constructorRead items then return p
  let (p,.comma :: xs) ← assertion items | none
  let (rhs,tail) ← right xs
  let [] ← close none tail | none
  return .query ⟨p,rhs⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewNumericScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.PrimitiveProto
