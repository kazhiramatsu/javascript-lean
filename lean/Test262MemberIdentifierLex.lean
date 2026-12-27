import Test262Identifier
import Test262CompoundAccess
import ObjectAssignmentProperty

/-!
Keep the raw/escaped distinction until MemberExpression context is
known. Only a property after a dot may contain escapes. Comments and
white space preserve that context.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.MemberIdentifier
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
abbrev Part := Runtime.Lex.Part

def afterDot (dot : Bool) : Part → Bool
  | .space _ => dot
  | .symbol .dot => true
  | _ => false

def token (dot line : Bool) (c : Char) (cs : List Char) : Option (Part × List Char) := do
  if dot && (idStart c || c == '\\') then
    let (x,_,rest) ← Identifier.read c cs
    return (.symbol (.word x),rest)
  Runtime.Lex.read false line c cs

def scan : Nat → Bool → Bool → List Char → Option Tokens
  | _,_,_,[] => some []
  | 0,_,_,_::_ => none
  | fuel+1,dot,line,c::cs => do
    let (part,rest) ← token dot line c cs
    let tail ← scan fuel (afterDot dot part) part.after rest
    return part.emit line tail

def lexAll (body : String) : Result Tokens :=
  match scan (body.utf8ByteSize+1) false false (bytes body) with
  | none => reject "syntax" "unsupported member assignment token"
  | some tokens => .ok tokens

inductive Scanned : Bool → Bool → List Char → Tokens → Prop where
  | endOfInput : Scanned dot line [] []
  | step : token dot line c cs = some (part,rest) →
      Scanned (afterDot dot part) part.after rest tail →
      Scanned dot line (c::cs) (part.emit line tail)

theorem scanned {dot line chars count ts} (done : scan count dot line chars = some ts) :
    Scanned dot line chars ts := by
  induction count generalizing dot line chars ts with
  | zero => cases chars <;> cases done; exact .endOfInput
  | succ n ih =>
    cases chars with
    | nil => cases done; exact .endOfInput
    | cons c cs =>
      rw [scan] at done
      obtain ⟨⟨part,rest⟩,read,more⟩ := unpack done
      obtain ⟨tail,found,endOfInput⟩ := unpack more
      cases endOfInput
      exact .step read (ih found)

theorem identifier_source {line c cs part rest}
    (start : idStart c || c == '\\')
    (read : token true line c cs = some (part,rest)) :
    ∃ x escaped used, Identifier.Spells c cs x escaped rest ∧ part = .symbol (.word x) ∧
      c::cs = (c::used) ++ rest ∧ rest.length < (c::cs).length ∧ Identifier.boundary rest = true := by
  rw [token,start] at read
  obtain ⟨⟨x,escaped,t⟩,ok,done⟩ := unpack read
  cases done
  obtain ⟨⟨used,eq⟩,length,_,boundary⟩ := Identifier.source ok
  exact ⟨_,_,used,Identifier.read_iff.mp ok,rfl,eq,length,boundary⟩

theorem lexed {body : String} {ts : Tokens} (read : lexAll body = .ok ts) :
    Scanned false false (bytes body) ts := by
  unfold lexAll at read
  cases hit : scan (body.utf8ByteSize + 1) false false (bytes body) with
  | none => rw [hit] at read; cases read
  | some tokens => rw [hit] at read; cases read; exact scanned hit
end JsProof.Test262.MemberIdentifier
