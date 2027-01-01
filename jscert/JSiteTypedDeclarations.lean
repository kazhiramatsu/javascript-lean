import JSiteTypedAddress

/-!
Track layout through declarative syntax, including repeated declaration
filtering and annotation. Opaque statement payloads do not authorize
variable extraction. Its recursive VarShape obligation remains separate.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
set_option Elab.async false
set_option backward.match.sparseCases false

theorem formed {k t ts} (r : route k (List.length ts) = some (k,List.length ts,"node"))
    (h : Collect (fun xs => Stable t (.node k xs)) [] ts) :
    Produces k ts t := by
  intro xs args
  rw [←args.width] at r
  cases ok : xs.all T.ok with
  | false => simpa [op,ok] using fault t k
  | true => exact stored r (args.collect ok [] h)

theorem programRule : Produces "prog_intro" [.t_bool,.seq .t_element] .t_prog := by
  apply formed r445
  intro x h good entries members ok _
  obtain ⟨b,rfl⟩ := h good
  obtain ⟨xs,rfl⟩ := members.1 rfl ok
  apply Program.intro
  intro e seen
  exact members.2 e seen (children (goodArgs ok) seen)

theorem markProgram : Produces "add_infos_prog" [.t_bool,.t_prog] .t_prog := by
  apply binary r81
  intro x p h layout ok hp _
  obtain ⟨b,rfl⟩ := h ok
  exact Program.mark (layout hp) b []

theorem buildBody : Produces "funcbody_intro" [.t_prog,.t_string] .t_funcbody := by
  apply formed r290
  intro p layout hp src _ _ _
  exact Body.body p src (layout hp)

theorem elementStatement : Produces "element_stat" [.t_stat] .t_element := by
  apply formed r177
  intro s _ _ _
  exact Item.statement s

theorem elementFunction : Produces "element_func_decl"
    [.t_string,.seq .t_string,.t_funcbody] .t_element := by
  apply formed r176
  intro n _ _ args _ _ body layout hb _
  exact Item.function n args (layout hb)

theorem literalText : Produces "literal_string" [.t_string] .t_literal := by
  apply formed r308
  intro x _ _ _
  exact .inr rfl

theorem bodyProgram : Produces "funcbody_prog" [.t_funcbody] .t_prog := by
  apply unary r292
  intro b layout hb _
  cases layout hb with
  | body _ _ tree => exact tree

theorem declarationBody : Produces "funcdecl_body" [.t_funcdecl] .t_funcbody := by
  apply unary r293
  intro d layout hd _
  cases layout hd with
  | intro _ _ body => exact body

theorem declaration (n params b : T) (body : Stable .t_funcbody b) :
    Stable .t_funcdecl (.node "funcdecl_intro" [n,params,b]) := by
  intro ok
  exact Declaration.intro n params (body (Site.first (Site.rest (Site.rest (goodArgs ok)))))

theorem programFunctions : Produces "prog_funcdecl" [.t_prog] (.seq .t_funcdecl) := by
  apply unary r444
  intro p layout hp
  cases layout hp with
  | intro b xs items =>
    let toDecl := fun e : T =>
      if e.tag == "element_func_decl" then some (T.node "funcdecl_intro" e.args) else none
    change Stable (.seq .t_funcdecl) (ls (xs.filterMap toDecl))
    apply listRule
    intro d seen
    obtain ⟨e,mem,eq⟩ := List.mem_filterMap.mp seen
    cases items e mem with
    | statement _ => cases eq
    | function n args body =>
      have same := Option.some.inj eq
      rw [←same]
      exact fun _ => Declaration.intro n args body

end JsProof.JSCert.Typed.Stored
