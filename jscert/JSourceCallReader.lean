import JSourceCallReaderRound

/-! Bind raw syntax to checked functions at every node. Check both the
entire output of the Flow parser and the input token spelling of the
recovered bodies. This includes every operand, whether or not its value
influences the return. No code is supplied from outside the expression. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallReader

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Control Local
open CallTree (Tree Code)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s src left right : String} {ts rest : Tokens} {q r : Code} {p : Pipe.Package}
  {plan : Surface} {args : List Surface} {fuel : Nat} {cmds : List Param.Command}

def check (ts : Tokens) : Option Code := do
  let plan ← decode ts
  let q ← CallTree.parse (modules plan)
  if emit (surface q) = ts then some q else none

def read (s : String) : Option Code := (lex s).bind check
def compile (s : String) : Option (E .t_expr) := (read s).map CallTree.expression

def Canonical (q : Code) := modules (surface q) = CallTree.raw q

structure Parsed (s : String) (q : Code) : Prop where
  tokens : lex s = some (emit (surface q))
  canonical : Canonical q
  valid : CallTree.Valid q

theorem check_iff :
    check ts = some q ↔ ts = emit (surface q) ∧ Canonical q ∧ CallTree.Valid q := by
  unfold check
  constructor
  · intro ok
    obtain ⟨plan,found,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨t,good,same⟩ := Option.bind_eq_some_iff.mp rest
    split at same
    · next eq =>
      cases same
      subst ts
      have exactPlan := Option.some.inj ((decode_emit _).symm.trans found)
      subst plan
      exact ⟨rfl,CallTree.parse_iff.mp good⟩
    · cases same
  · rintro ⟨rfl,canonical,valid⟩
    have parsed := CallTree.parse_iff.mpr ⟨canonical,valid⟩
    rw [decode_emit]
    exact Option.bind_eq_some_iff.mpr ⟨_,rfl,Option.bind_eq_some_iff.mpr ⟨_,parsed,
      ite_eq_left rfl⟩⟩

theorem read_iff : read s = some q ↔ Parsed s q := by
  rw [read,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨ts,lexed,ok⟩
    obtain ⟨rfl,canonical,valid⟩ := check_iff.mp ok
    exact ⟨lexed,canonical,valid⟩
  · intro h
    exact ⟨_,h.tokens,check_iff.mpr ⟨rfl,h.canonical,h.valid⟩⟩

theorem compile_iff {e : E .t_expr} :
    compile s = some e ↔ ∃ q, Parsed s q ∧ CallTree.expression q = e := by
  simp only [compile,Option.map_eq_some_iff,read_iff]

theorem Parsed.unique (first : Parsed s q) (other : Parsed s r) : q = r :=
  Option.some.inj ((read_iff.mpr first).symm.trans (read_iff.mpr other))

theorem Parsed.parse (h : Parsed s q) : CallTree.parse (modules (surface q)) = some q :=
  CallTree.parse_iff.mpr ⟨h.canonical,h.valid⟩

theorem Parsed.compiled (h : Parsed s q) :
    compile s = CallTree.compile (modules (surface q)) := by
  rw [compile,CallTree.compile,read_iff.mpr h,h.parse]

theorem Parsed.consumed (h : Parsed s q) (lexed : lex s = some ts) :
    expr (2*ts.length) ts = some (surface q,[]) := by
  rw [Option.some.inj (lexed.symm.trans h.tokens)]
  exact decode_iff.mp (decode_emit _)

theorem rejects_tail (lexed : lex s = some (emit plan ++ rest)) (more : rest ≠ []) :
    read s = none := by
  rw [read,lexed]
  change check _ = none
  rw [check,trailing plan more]
  rfl

theorem rejects_lex (bad : lex s = none) : read s = none := by rw [read,bad]; rfl

theorem rejects_oversize (tooBig : limit < s.utf8ByteSize) : read s = none :=
  rejects_lex (overflow tooBig)

end JsProof.JSCert.Source.CallReader

#print axioms JsProof.JSCert.Source.CallReader.check_iff
#print axioms JsProof.JSCert.Source.CallReader.read_iff
#print axioms JsProof.JSCert.Source.CallReader.compile_iff
#print axioms JsProof.JSCert.Source.CallReader.Parsed.unique
#print axioms JsProof.JSCert.Source.CallReader.Parsed.parse
#print axioms JsProof.JSCert.Source.CallReader.Parsed.compiled
#print axioms JsProof.JSCert.Source.CallReader.Parsed.consumed
#print axioms JsProof.JSCert.Source.CallReader.rejects_tail
#print axioms JsProof.JSCert.Source.CallReader.rejects_lex
#print axioms JsProof.JSCert.Source.CallReader.rejects_oversize
