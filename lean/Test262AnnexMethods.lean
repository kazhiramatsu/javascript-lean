import Test262Properties
import Test262Constructors

/-!
ECMA-262 (2025), Annex B.2.1–B.2.3. These tables apply in a realm
implementing the additional web features. Keep them separate from the
standard library so a proof in another realm cannot silently assume an
optional global. The name of an alias belongs to the original function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AnnexMethods
open Properties

def text : Table :=
  let proto := ["String","prototype"]
  let unary := ["anchor","fontcolor","fontsize","link"]
  let nullary := ["big","blink","bold","fixed","italics","small","strike","sub","sup"]
  [⟨proto,"substr","substr",2⟩,⟨proto,"trimLeft","trimStart",0⟩,⟨proto,"trimRight","trimEnd",0⟩] ++
    unary.map (fun k => ⟨proto,k,k,1⟩) ++ nullary.map (fun k => ⟨proto,k,k,0⟩)

def dates : Table :=
  let proto := ["Date","prototype"]
  [⟨proto,"getYear","getYear",0⟩,⟨proto,"setYear","setYear",1⟩,
    ⟨proto,"toGMTString","toUTCString",0⟩]

def library : Constructors.Library
  | "String" => text
  | "Date" => dates
  | _ => []

def globals (owner : List String) : Table :=
  [⟨owner,"escape","escape",1⟩,⟨owner,"unescape","unescape",1⟩]

def properties : List Statement → Table
  | s::_ => match s.target with
    | [name] => if name = "escape" ∨ name = "unescape" then globals [] else []
    | root::_::_ => library root
    | _ => []
  | _ => []

theorem path_only {s t : Statement} {xs ys : List Statement} (eq : s.target = t.target) :
    properties (s::xs) = properties (t::ys) := by rw [properties,properties,eq]

theorem probe {ss : List Statement} (ok : check (properties ss) ss = true) :
    ∃ s p, ss = [s] ∧ p.entry ∈ properties ss ∧ Matches s p ∧ Executes s p := by
  cases (completes_iff _ _).mp ok with
  | single h =>
    obtain ⟨p,_,mem,_,_,_,matched,run⟩ := h
    exact ⟨_,_,rfl,mem,matched,run⟩

theorem no_construct {ss : List Constructors.Statement}
    (ok : Constructors.check library ss = true) : Constructors.Completes library ss :=
  (Constructors.completes_iff _ _).mp ok

end JsProof.Test262.AnnexMethods
