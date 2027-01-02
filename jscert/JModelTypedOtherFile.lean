import JModelTypedOtherLoop
import JModelGroupedSource

/-!
The original staged reader accepts a binary tree of fragments with
two LF characters at each join. Reconstruct those exact separators
while flattening token lists. Only the resulting tokens reach the parser.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TypedOtherFile
open Test262 Objects Test262.TypedOtherSet
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Files (Fragments)
open TypedOtherLoop (Body body_iff)
open Flow (Plan Runs System)
variable {W Q R : Type} {sys : System W Q R} {s t : W}
  {tree : Fragments} {xs : TypedOtherSet.Tokens} {raw : String}

def scan : Fragments → Plan W Q R (TypedOtherSet.Tokens × String)
  | .atom text => match fragment text with
    | some ts => .done (ts,text)
    | none => .blocked "unsupported set fragment"
  | .join l r =>
    (scan l).bind fun a => (scan r).bind fun b => .done (a.1 ++ b.1,a.2 ++ "\n\n" ++ b.2)

theorem decoded (hit : Runs sys (scan tree) s (xs,raw) t) : Scanned raw xs ∧ t = s := by
  induction tree generalizing xs raw s t with
  | atom text =>
    rw [scan] at hit
    cases read : fragment text with
    | none => rw [read] at hit; cases hit
    | some ts =>
      rw [read] at hit
      obtain ⟨eq,rfl⟩ := Runs.done_iff.mp hit
      cases eq
      exact ⟨.leaf read,rfl⟩
  | join l r left right =>
    rw [scan,Runs.bind_iff] at hit
    obtain ⟨⟨a,u⟩,h,first,rest⟩ := hit
    obtain ⟨⟨b,v⟩,k,second,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨x,rfl⟩ := left first
    obtain ⟨y,rfl⟩ := right second
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp last
    cases eq
    exact ⟨.join x y,rfl⟩

theorem supplied (spec : Scanned raw xs) :
    ∃ cuts, Runs sys (scan cuts) s (xs,raw) s := by
  induction spec with
  | @leaf text ts parsed =>
    refine ⟨.atom text,?_⟩
    rw [scan,parsed]
    exact .done
  | join _ _ l r =>
    obtain ⟨a,first⟩ := l
    obtain ⟨b,last⟩ := r
    refine ⟨.join a b,?_⟩
    rw [scan]
    exact first.bind (last.bind .done)

def Evidence (p : TypedOtherSet.Program) :=
  ∀ le half, ∀ e ∈ (family p.big).elements half, TypedOtherLoop.Body p le e

theorem evidence_iff : Evidence p ↔ TypedOtherSet.Passed p := by
  constructor
  · intro done le half
    exact TypedArrayFamily.visits_iff.mpr (fun e hit => body_iff.mp (done le half e hit))
  · intro done le half e hit
    exact body_iff.mpr (TypedArrayFamily.visits_iff.mp (done le half) e hit)

def Source (sys : System W Q R) (s : W) (strict : Bool) (src : String) :=
  ∃ pre body cuts, src = script strict (pre ++ body) ∧ headerGrammar pre = true ∧
    Flow.wp sys (scan cuts) (fun pair t =>
      t = s ∧ pair.2 = body ∧ ∃ p, TypedOtherSet.parse pair.1 = some p ∧ Evidence p) s

theorem file (sys : System W Q R) (s : W) {strict : Bool} {src : String} :
    TypedOtherSet.Pass strict src ↔ Source sys s strict src := by
  constructor
  · rintro ⟨pre,body,ts,p,eq,head,read,parsed,ran⟩
    obtain ⟨cuts,run⟩ := supplied (sys := sys) (s := s) read
    exact ⟨pre,body,cuts,eq,(headerOK_eq pre).symm.trans head,(ts,body),s,run,rfl,rfl,
      p,parsed,evidence_iff.mpr ran⟩
  · rintro ⟨pre,body,_,eq,head,⟨ts,full⟩,t,run,_,same,p,parsed,ran⟩
    change full = body at same
    subst body
    exact ⟨pre,full,ts,p,eq,(headerOK_eq pre).trans head,(decoded run).1,parsed,evidence_iff.mp ran⟩

end JsProof.JSCert.Registered.TypedOtherFile
