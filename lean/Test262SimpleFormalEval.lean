import Test262SimpleFormalEvalRead

/-!
Strict direct eval catches the early SyntaxError before any assignment. A legal head in the same state would allocate a fresh function and create the x property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SimpleFormalEval
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype deny)
open TopLevel (Env)
open SimpleFormal (Head head initial freshObject Created created host rx)
open LexicalDynamic (exactDirective directive_iff)
open AnnexConflict (Decoded textArgument)
open GeneratorMeta (unpack)

/-- Exception allocation and the internal state of the assertion helper
are unobserved. The world here projects the ordinary objects reachable
before eval and a new ordinary RHS function on the successful branch. -/
inductive Resolution where
  | syntaxError
  | assigned (value : V)
  deriving Repr

def store (h : Head) (state : Heap Unit) : Option (Resolution × Heap Unit) := do
  let (id,t) := ordinary state (h.display "") h.params.length
  let (.normal true,out) ← Objects.set deny t 6 (key "x") (.object id) (.object 6) 2 | none
  pure (.assigned (.object id),out)

def perform (strict : Bool) (h : Head) (state : Heap Unit) : Option (Resolution × Heap Unit) :=
  if h.allowed strict then store h state else some (.syntaxError,state)

theorem early_iff {strict h state final} :
    perform strict h state = some (.syntaxError,final) ↔
      ¬ h.Legal strict ∧ final = state := by
  rw [perform,← Head.allowed_iff]
  split
  · rename_i yes
    constructor
    · intro ok
      obtain ⟨⟨c,t⟩,_,rest⟩ := unpack ok
      cases c with
      | normal b => cases b <;> cases rest
      | _ => cases rest
    · exact fun e => False.elim (e.1 yes)
  · rename_i no
    exact ⟨fun h => by cases h;exact ⟨no,rfl⟩,fun h => by rw [h.2]⟩

def written (h : Head) :=
  let t := (ordinary during (h.display "") h.params.length).2
  t.setNode 6 (freshObject.put (key "x") (.fresh (.object 10)))

theorem permitted {h : Head} {strict} (ok : h.Legal strict) :
    perform strict h during = some (.assigned (.object 10),written h) ∧
      Get deny (written h) 6 (key "x") (.object 6) 1 (.normal (.object 10),written h) := by
  rw [perform,ite_eq_left (Head.allowed_iff.mpr ok)]
  exact ⟨rfl,get_iff.mpr rfl⟩

def approved (p : Program) :=
  match decode p.code with
  | some h => !h.allowed true
  | none => false

def Effects (p : Program) :=
  Ready ∧ ∃ h, Parsed p.code h ∧
    perform true h during = some (.syntaxError,during) ∧
    perform false h during = some (.assigned (.object 10),written h) ∧
    Get deny (written h) 6 (key "x") (.object 6) 1 (.normal (.object 10),written h)

theorem approved_iff {p} : approved p = true ↔ Effects p := by
  constructor
  · intro ok
    rw [approved] at ok
    cases d : decode p.code with
    | none => rw [d] at ok;cases ok
    | some h =>
      rw [d,Bool.not_eq_true',← Bool.not_eq_true,Head.allowed_iff] at ok
      exact ⟨ready,h,decode_iff.mp d,early_iff.mpr ⟨ok,rfl⟩,permitted (fun bad => nomatch bad)⟩
  · rintro ⟨_,h,parsed,error,_⟩
    rw [approved,parsed.1,Bool.not_eq_true',← Bool.not_eq_true,Head.allowed_iff]
    exact (early_iff.mp error).1

def Pass (effective : String) :=
  ∃ ts p, LexedWith lex false effective ts ∧ parse ts = some p ∧ Effects p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) :
    Pass (script false raw) :=
  ⟨_,_,lexedWith lex bind comment tokens false,parsed,approved_iff.mp ok⟩

theorem Pass.replay {src} (ok : Pass src) :
    ∃ ts p, LexedWith lex false src ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,scan,source,e⟩ := ok
  exact ⟨ts,p,scan,source,approved_iff.mpr e⟩

end JsProof.Test262.SimpleFormalEval
