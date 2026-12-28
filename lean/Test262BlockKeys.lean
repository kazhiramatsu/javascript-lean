import Test262BlockKeysRead
import Test262CompletionsValue

/-!
Only nonempty completed helper sequences pass. Successful checks expose the full operational evidence in either Script mode. Mixed-object captures always produce five distinct keys and five matching invocations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockKeys
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take numberToken textToken)
open FunctionNew.Read (Reader)
open Objects
open Objects.ForIn (Walk still start Visible)
open ForOf.Lexical (Memory Closure Answer collect)
open EditScripts (Realm ops)

/-- A successful script ends in the last assert.sameValue call or
in the second helper falling off the end of its function body. -/
def finish (strict : Bool) (v : Completions.Scalar) :=
  let directive := if strict then Completions.returned (.text (ascii "use strict"))
    else Completions.empty
  (Completions.append directive (Completions.returned v)).asValue

theorem finished (strict : Bool) (v : Completions.Scalar) : finish strict v = v := by
  cases strict <;> rfl

def check : Program → Bool
  | .props rs =>
    match run EditScripts.initial none rs with
    | some (_,some _) => true
    | _ => false
  | .captures a b c =>
    match closureRun (.mixed a b c) with
    | some _ => true
    | _ => false

def Performed : Program → Prop
  | .props rs => ∃ h i, Series EditScripts.initial none rs h (some i)
  | .captures a b c =>
    ∃ h m fs first second, Repeated (.mixed a b c) first second h m fs

structure Effects (strict : Bool) (p : Program) : Prop where
  body : Performed p
  output : finish strict .undef = .undef

theorem check_iff (strict : Bool) (p : Program) : check p = true ↔ Effects strict p := by
  cases p with
  | props rs =>
    constructor
    · intro ok
      rw [check] at ok
      cases e : run EditScripts.initial none rs with
      | none => rw [e] at ok; cases ok
      | some state =>
        obtain ⟨h,i⟩ := state
        cases i with
        | none => rw [e] at ok; cases ok
        | some n => exact ⟨⟨h,n,run_iff.mp e⟩,finished strict _⟩
    · intro ok
      obtain ⟨h,i,steps⟩ := ok.body
      rw [check,run_iff.mpr steps]
  | captures a b c =>
    constructor
    · intro ok
      rw [check] at ok
      cases e : closureRun (.mixed a b c) with
      | none => rw [e] at ok; cases ok
      | some out =>
        obtain ⟨h,m,fs⟩ := out
        exact ⟨⟨h,m,fs,closure_iff.mp e⟩,finished strict _⟩
    · intro ok
      obtain ⟨h,m,fs,w⟩ := ok.body
      rw [check,closure_iff.mpr w]

def mixedKeys := [ascii "a",ascii "b",ascii "c",ascii "d",ascii "e"]

theorem Effects.five {strict a b c} (ok : Effects strict (.captures a b c)) :
    ∃ h m fs, Repeated (.mixed a b c) mixedKeys mixedKeys h m fs ∧
      fs.length = 5 ∧ ForOf.Lexical.invokeList m (fs.map Prod.snd) =
        ForOf.Lexical.answers (mixedKeys.map text) := by
  obtain ⟨h,m,fs,first,second,w⟩ := ok.body
  have e : first = mixedKeys :=
    Option.some.inj ((names_iff.mpr w.keys).symm.trans (accessors a b c).2.2)
  have e' := w.keys.again w.again
  subst second
  subst first
  exact ⟨h,m,fs,w,w.called.count,w.correspondence.2.2.2⟩

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects caller p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff caller p).mpr ok⟩

theorem Pass.effects {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ Read.script ts = some (p,[]) ∧
      ∀ mode, Effects mode p := by
  obtain ⟨ts,p,lexed,parsed,verified⟩ := replay ok
  exact ⟨ts,p,lexed,parse_iff.mp parsed,fun mode => (check_iff mode p).mp verified⟩

end JsProof.Test262.BlockKeys
