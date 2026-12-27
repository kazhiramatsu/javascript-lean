import Test262MemberIdentifierFacts

/-!
A successful assignment checks the receiver, the expression result,
its own descriptor and any independent observation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.MemberIdentifier
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)

def Passed (strict : Bool) (p : Program) (h : World) : Prop := p.frame.Passed strict h

variable {strict : Bool} {p : Program} {h : World} {f : Frame}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := frame_iff

theorem plain {x name : String} {value : V} {q : Query}
    (ok : Passed strict (.plain x name value q) h) :
    q.property = GeneratorMeta.ascii name ∧ q.expected = value ∧
    ∃ id o, h.node id = some o ∧ o.own (.string q.property) = some (.fresh value) := by
  obtain ⟨_,label,o,idx,node,slot,observed⟩ := ok
  have same : GeneratorMeta.ascii name = label := unchanged_lookup.mp idx
  have relevant : Observed h _ label (some q) := observed
  obtain ⟨qname,expected⟩ := actual_value node slot relevant
  refine ⟨qname.trans same.symm,expected,_,_,node,?_⟩
  rw [qname]
  exact slot

theorem call_receiver {arrow : ObjectId} (ok : f.Passed strict h) (id : f.call = some arrow) :
    ObjectBox.lookup f.heap "f" = some (.object arrow) ∧
    f.heap.node arrow = some (callable "f") ∧
    ObjectBox.lookup f.heap f.name = some (.object f.id) := by
  obtain ⟨b,x,_,_,_,base,_⟩ := Objects.Assignment.Property.success.mp ok.1
  obtain ⟨rfl,rfl,lookup⟩ := base_receiver base
  unfold Frame.base at base
  obtain ⟨_,allowed,_⟩ := unpack base
  unfold Frame.authorized at allowed
  rw [id] at allowed
  obtain ⟨_,hit,found⟩ := unpack allowed
  exact ⟨of_decide_eq_true (guarded hit),of_decide_eq_true (guarded found),lookup⟩

theorem check_iff : p.check strict = true ↔ ∃ last, Passed strict p last := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run strict with
    | none => rw [hit] at ok; cases ok
    | some last => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨last,proof⟩
    rw [run_iff.mpr proof]; rfl

theorem Passed.unique {u : World} (a : Passed strict p h) (b : Passed strict p u) :
    h = u := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body ts p h, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ lexAll body = .ok ts ∧ Scanned false false (bytes body) ts ∧
    parse ts = some p ∧ Passed strict p h

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) := by
  obtain ⟨h,ok⟩ := check_iff.mp checked
  exact ⟨header,body,ts,p,h,congrArg (script strict) bind,comment,lex,lexed lex,read,ok⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  rw [Program.both,Bool.and_eq_true] at checked
  cases mode with
  | false => exact pass bind comment lex read checked.1
  | true => exact pass bind comment lex read checked.2
end JsProof.Test262.MemberIdentifier
