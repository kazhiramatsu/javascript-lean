import JModelUint8FactoryCall
import JModelUint8GuardFile

/-!
Project the two static method calls, direct and inherited, onto one
heap. The alias and prototype reads are actual Get operations. The
subclass declaration allocates its own constructor and prototype.
Its constructor remains uncalled in the final heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8FactoryFile
open Test262 Objects Objects.Uint8Text Test262.Uint8Store
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Values (Text)
open Test262.Uint8Factory
open Uint8Guard (key)
open Uint8FactoryCall (codec codec_iff called)
variable {p : Uint8Factory.Program} {xs ys : List Nat}

def Read (h : World) (i : Nat) (k : Key) (fuel j : Nat) :=
  ∀ call, Ends (Uint8Fields.property call fuel i k) h (.normal (.object j)) h

theorem read_iff {h : World} {i fuel j : Nat} {k : Key} :
    Read h i k fuel j ↔ ∀ call, Get call h i k (.object i) fuel (.normal (.object j),h) :=
  ⟨fun reads call => get_iff.mpr (ImmutableMachine.action.mp (reads call)),
    fun reads call => ImmutableMachine.action.mpr (get_iff.mp (reads call))⟩

def Facts (p : Uint8Factory.Program) (xs ys : List Nat) :=
  Constructors.Binds MethodExtensions.edition26 p.m.method.path.names p.m.method.entry ∧
  Read (Uint8Factory.start p.m) 0 (key p.m.method.key) 1 2 ∧
  Ends (codec p.m .undef p.direct) [] (.fresh xs) [] ∧
  Read (left p.m xs) 0 (key "prototype") 1 1 ∧ prototype (left p.m xs) 3 = some 1 ∧
  prototype (derived p.m xs) 5 = some 0 ∧ prototype (derived p.m xs) 6 = some 1 ∧
  Read (derived p.m xs) 5 (key p.m.method.key) 2 2 ∧
  Ends (codec p.m (.object 5) p.viaSubclass) [] (.fresh ys) [] ∧
  Read (finalHeap p.m xs ys) 0 (key "prototype") 1 1 ∧
  prototype (finalHeap p.m xs ys) 7 = some 1 ∧
  (finalHeap p.m xs ys).extra.images = [⟨3,4,xs⟩,⟨7,8,ys⟩] ∧
  (finalHeap p.m xs ys).extra.constructed = 0

theorem facts_iff : Facts p xs ys ↔ Finished p xs ys := by
  constructor
  · rintro ⟨law,get,first,check1,proto1,parent,proto,get2,second,check2,proto2,images,skipped⟩
    exact ⟨law,read_iff.mp get,codec_iff.mp first,allocate (codec_iff.mp first) _ (Uint8Factory.start p.m),
      read_iff.mp check1,proto1,⟨parent,proto⟩,read_iff.mp get2,codec_iff.mp second,
      allocate (codec_iff.mp second) _ (derived p.m xs),read_iff.mp check2,proto2,images,skipped⟩
  · intro ok
    exact ⟨ok.law,read_iff.mpr ok.alias,codec_iff.mpr ok.first,read_iff.mpr ok.firstCheck,
      ok.firstPrototype,ok.declaration.1,ok.declaration.2,read_iff.mpr ok.subclass,
      codec_iff.mpr ok.second,read_iff.mpr ok.secondCheck,ok.secondPrototype,ok.images,ok.skipped⟩

def execute (p : Uint8Factory.Program) :=
  (Uint8FactoryCall.run p.m .undef p.direct).bind fun first =>
    (Flow.Linear.emit (fun h => ((),extend h))).bind fun _ =>
      (Uint8FactoryCall.run p.m (.object 5) p.viaSubclass).bind fun second =>
        .done (first,second)

theorem effects (ok : Facts p xs ys) :
    Ends (execute p) (Uint8Factory.start p.m) (.normal (.object 3),.normal (.object 7)) (finalHeap p.m xs ys) ∧
    Uint8GuardFile.Allocated (.full xs) ∧ Uint8GuardFile.Allocated (.full ys) ∧
    prototype (finalHeap p.m xs ys) 7 ≠ some 6 := by
  have f := facts_iff.mp ok
  refine ⟨?_,Uint8GuardFile.allocated_iff.mpr f.first.bytes,
    Uint8GuardFile.allocated_iff.mpr f.second.bytes,(distinct p.m xs ys).2.2⟩
  refine AsyncMachine.bind.mpr ⟨_,_,called.mpr f.firstCall,?_⟩
  refine AsyncMachine.bind.mpr ⟨(),derived p.m xs,?_,?_⟩
  · rw [AsyncMachine.relation,Flow.Linear.runs_iff]; rfl
  · exact AsyncMachine.bind.mpr ⟨_,_,called.mpr f.secondCall,AsyncMachine.relation.mpr .done⟩

def Evidence (p : Uint8Factory.Program) := ∃ xs ys, Facts p xs ys

theorem evidence_iff : Evidence p ↔ Uint8Factory.Runs p :=
  exists_congr fun _ => exists_congr fun _ => facts_iff

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} :
    Uint8Factory.Pass strict src ↔ Accepted sys s Uint8Factory.lex Uint8Factory.parse
      strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,l,r,h⟩ => ⟨ts,p,l,r,evidence_iff.mpr h⟩,
    fun ⟨ts,p,l,r,h⟩ => ⟨ts,p,l,r,evidence_iff.mp h⟩⟩

end JsProof.JSCert.Registered.Uint8FactoryFile
