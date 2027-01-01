import FlowTypedArrayPropertyScript

/-!
Both literal orders share the same scanner, syntax and VM. The
helper's ordinary heap is separate from the suite's intrinsic lookup
table, as in TypedArrayProperties.Checked. One trace constructs the
canonical heap from scratch. Another works for every matching heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayPropertyComposition
open Objects Flow.Linear TypedArrayProperties BuiltinProbe
open TypedArrayBrands (Store V Ref)
open TypedArrayBrandComposition (resolveRef reference_eq)
open DataViewFlow (Trace)
variable {h t u : Store} {p : Place} {e : Expectation} {pr : TypedArrayProperties.Program}
  {xs ys : List Setup} {strict : Bool}
open BuiltinProbeComposition (helper last specimen Expansion)
variable {S : Type} {call : Calls S} {exp : Expansion S} {before after : Heap S} {o : Object}


structure File (pr : TypedArrayProperties.Program) (h : Store) (p : Place) (e : Expectation) : Prop where
  constructed : ∀ call exp, Sample exp call pr h p e (last p p.sample (specimen p))
  contextual : ∀ (S : Type) (call : Calls S) (exp : Expansion S) (before : Heap S) (o : Object),
    before.node p.holder = some o → o.own p.key = some p.cell.descriptor →
    Run exp call pr before h p e (last p before o)

theorem file_iff : File pr h p e ↔ Checked pr h p e := by
  constructor
  · intro f
    exact (sample_iff.mp (f.constructed (fun _ _ _ s => (.typeError,s)) (fun _ => .done ()))).1
  · intro done
    exact ⟨realize done,fun _ c exp _ _ node own => on_heap done node own c exp⟩

theorem obtained {pr : TypedArrayProperties.Program} :
    check pr = true ↔ ∃ h p e, File pr h p e :=
  verified_iff.trans (exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => file_iff.symm)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts body h place expected,
    LexedWith (AccessorScan.lexCut a b) strict effective ts ∧
    parse ts = some body ∧ File body h place expected

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TypedArrayProperties.Pass strict effective := by
  constructor
  · rintro ⟨a,b,ts,body,h,place,expected,lex,parsed,file⟩
    have ok := file_iff.mp file
    exact ⟨a,b,ts,body,h,place,expected,lex,parsed,ok,ok.realized⟩
  · rintro ⟨a,b,ts,body,h,place,expected,lex,parsed,ok,_⟩
    exact ⟨a,b,ts,body,h,place,expected,lex,parsed,file_iff.mpr ok⟩

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AccessorScan.lexCut a b body = .ok ts) (parsed : parse ts = some pr)
    (ok : check pr = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨h,p,e,file⟩ := obtained.mp ok
  exact ⟨a,b,ts,pr,h,p,e,lexedWith _ bind comment tokens strict,parsed,file⟩

end JsProof.Test262.TypedArrayPropertyComposition
