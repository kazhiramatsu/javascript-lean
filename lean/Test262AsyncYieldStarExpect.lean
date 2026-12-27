import Test262AsyncYieldStarOrder

/-!
An independent effect contract predicts both the user-visible log and actual method/getter invocations. It does not call the interpreter. A leading next is cached once. An abrupt method is acquired afresh on both abrupt requests.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar
open Values (Text)

def Program.argument (p : Program) (i : Nat) : Val :=
  match element p.rounds i with
  | some r => .primitive r.request.input
  | none => .undef

def Program.arguments (p : Program) : Val × Val :=
  match p.setup.first with
  | .getters .. => (.undef,p.argument 1)
  | .method .. => (p.argument 1,p.argument 2)

def Program.opening (p : Program) : List Event :=
  let s := p.setup
  let start := Event.mk p.body.before none none none
  match s.first with
  | .getters labels other =>
    let selection := if s.asyncMode then [] else [Event.mk other none none none]
    start :: selection ++ [.get labels.getter 0,.call labels.call 0 [],.get s.labels.getter 1]
  | .method first _ => [start,{name := first}]

def ResultObject.effects (r : ResultObject) (id : Nat) (index : Nat) : List Event :=
  let access := [Event.get r.getDone id,.get r.getValue id]
  match r.wrapper with
  | none => access
  | some w => .get w.sites.getter (id+2) ::
      .call w.sites.call (id+2) (resolutionArgs index) :: access

def Setup.forward (s : Setup) (arg : Val) : List Event :=
  let call := Event.call s.labels.call 1 [arg]
  if s.method == .next then [call] else [.get s.labels.getter 1,call]

def Program.events (p : Program) : List Event :=
  let s := p.setup
  let tail := match p.body.tail with
    | none => []
    | some (after,_) => [Event.result after s.answer2.value]
  p.opening ++ s.forward p.arguments.1 ++ s.answer1.effects 3 0 ++
    s.forward p.arguments.2 ++ s.answer2.effects 4 2 ++ tail

def Setup.entry (s : Setup) : List Invocation :=
  match s.first with
  | .getters .. =>
    let miss := if s.asyncMode then [] else [Invocation.mk 21 0 []]
    miss ++ [⟨20,0,[]⟩,⟨7,0,[]⟩,⟨23,1,[]⟩]
  | .method .. => [⟨7,0,[]⟩,⟨22,1,[]⟩,⟨8,1,[.undef]⟩]

def Setup.resume (s : Setup) (arg : Val) (n : Nat) : List Invocation :=
  let get := if s.method == .next then [] else [Invocation.mk 23 1 []]
  let resolve := if !s.asyncMode then [] else
    [Invocation.mk (24+n) (5+n) [],⟨10+n,5+n,resolutionArgs (2*n)⟩]
  get ++ [Invocation.mk 9 1 [arg]] ++ resolve ++
    [Invocation.mk (27+2*n) (3+n) [],⟨26+2*n,3+n,[]⟩]

def Program.effects (p : Program) : Effects :=
  let s := p.setup
  let called := s.entry ++ s.resume p.arguments.1 0 ++ s.resume p.arguments.2 1
  ⟨p.events,called,2,if s.asyncMode then [(32,4),(30,3)] else []⟩

def Program.replies (p : Program) : List Reply :=
  let s := p.setup
  let last := match p.body.tail with
    | some (_,v) => v
    | none => s.answer2.value
  let main := [Reply.mk s.answer1.value false,⟨last,true⟩]
  match s.first with
  | .getters .. => main
  | .method _ v => ⟨v,false⟩ :: main

def acquisitions (xs : List Invocation) : Nat :=
  (xs.filter fun x => x.fn == 22 || x.fn == 23).length

theorem lookup_count (p : Program) :
    acquisitions p.effects.entered = (if p.setup.method == .next then 1 else 3) := by
  rcases p with ⟨⟨mode,method,origin,_,_,_,_⟩,_,_,_,_,_⟩
  cases mode <;> cases method <;> cases origin <;> rfl

end JsProof.Test262.AsyncYieldStar
