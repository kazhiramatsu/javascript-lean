import Test262CompoundPrivateSyntax

/-!
Install the class with the existing private-brand machinery.
Public readback methods use the same closure owner as the updating
method. The two bodies beyond the small class IR (the assignment
itself and the flag setter) are dispatched by their installed identities.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundPrivate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Compound (Operator Binary)
open Classes (Memory Address Slot)

def field (name : String) (hidden : Bool) (value : Datum) : Classes.Element :=
  ⟨false,.field ⟨name,hidden,.value (.literal value)⟩⟩

def method (name : String) (kind : Classes.MethodKind) (body : Classes.Body) : Classes.Element :=
  ⟨false,.method name kind body⟩

def getter (value : Datum) :=
  method "field" .getter { result := .value (.literal value) }

def capture := method "field" .setter
  { effect := some (.write .self "setterCalledWith" .parameter) }

def Member.elements : Member → List Classes.Element
  | .data old => [field "field" true old]
  | .method => [CompoundPrivate.method "privateMethod" .hidden {}]
  | .getter old => [CompoundPrivate.getter old]
  | .capture old =>
    [field "setterCalledWith" true .undef,CompoundPrivate.getter old,CompoundPrivate.capture]
  | .signal old =>
    [field "setterWasCalled" false (.flag false),CompoundPrivate.getter old,CompoundPrivate.method "field" .setter {}]

def helper (name label : String) :=
  method name .ordinary { result := .read .self label }

def Program.helpers (p : Program) : List Classes.Element :=
  match p.member,p.arg with
  | .data _,_ => [helper "fieldValue" "field"]
  | .capture _,_ => [helper "setterCalledWithValue" "setterCalledWith"]
  | .method,.forbidden _ => [helper "getPrivateMethodFunctionObject" "privateMethod"]
  | _,_ => []

def Program.decl (p : Program) : Classes.ClassDecl :=
  ⟨"C",none,p.member.elements ++ [method "compoundAssignment" .ordinary {}] ++ p.helpers⟩

abbrev applyCode := Classes.applyCode 4

def Program.make (p : Program) : Option (Address × HeapState) := do
  let (.normal (),classHeap) ← Classes.declare applyCode Classes.empty p.decl | none
  let (.normal receiver,h) ← Classes.construct applyCode classHeap "C" | none
  let methodId ← Classes.publicMethod h receiver "compoundAssignment"
  let code ← Classes.lookup methodId h.extra.functions
  return (⟨receiver,code.owner,p.member.label⟩,h)

def Program.Installed (p : Program) (a : Address) (h : HeapState) : Prop :=
  ∃ classHeap methodId code,
    Classes.declare applyCode Classes.empty p.decl = some (.normal (),classHeap) ∧
    Classes.construct applyCode classHeap "C" = some (.normal a.receiver,h) ∧
    Classes.publicMethod h a.receiver "compoundAssignment" = some methodId ∧
    Classes.lookup methodId h.extra.functions = some code ∧ code.owner = a.owner ∧
    a.label = p.member.label

theorem make_iff {p : Program} {a : Address} {h : HeapState} :
    p.make = some (a,h) ↔ p.Installed a h := by
  rw [Program.make]
  constructor
  · intro ok
    obtain ⟨⟨out,m⟩,decl,next⟩ := unpack ok
    cases out with
    | typeError | throwValue => cases next
    | normal v =>
      cases v
      obtain ⟨⟨c,t⟩,constructed,more⟩ := unpack next
      cases c with
      | typeError | throwValue => cases more
      | normal i =>
        obtain ⟨fn,lookup,more⟩ := unpack more
        obtain ⟨code,closed,done⟩ := unpack more
        cases done
        exact ⟨_,_,_,decl,constructed,lookup,closed,rfl,rfl⟩
  · rintro ⟨m,id,code,decl,constructed,lookup,closed,owner,label⟩
    refine repack decl (repack constructed (repack lookup (repack closed ?_)))
    rw [owner,← label]; rfl
end JsProof.Test262.CompoundPrivate
