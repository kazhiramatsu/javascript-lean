import JSiteTypedAddress

/-!
Track layout through declarative syntax, including repeated declaration
filtering and annotation. Variable extraction follows the recursive scan.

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

theorem parameters {x : T} (layout : Stable (.seq .t_string) x) (ok : x.ok = true) :
    Params x := by
  obtain ⟨xs,rfl⟩ := layout.1 rfl ok
  exact ⟨xs,rfl,fun v mem => layout.2 v mem (children (goodArgs ok) mem)⟩

theorem nameList {xs : List T} (names : Names xs) : Stable (.seq .t_string) (ls xs) :=
  listRule (fun y mem _ => names y mem)

theorem variables : Produces "prog_vardecl" [.t_prog] (.seq .t_string) := by
  apply unary r447
  intro p layout ok
  exact nameList (layout ok).collect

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
  intro s valid ok _
  exact Item.statement s (valid ok)

theorem elementFunction : Produces "element_func_decl"
    [.t_string,.seq .t_string,.t_funcbody] .t_element := by
  apply formed r176
  intro n name hn args entries he body layout hb _
  exact Item.function n args (name hn) (parameters entries he) (layout hb)

theorem literalText : Produces "literal_string" [.t_string] .t_literal := by
  apply formed r308
  intro x name ok _
  obtain ⟨u,rfl⟩ := name ok
  exact .inr ⟨_,.text u,rfl,rfl⟩

theorem bodyProgram : Produces "funcbody_prog" [.t_funcbody] .t_prog := by
  apply unary r292
  intro b layout hb _
  cases layout hb with
  | body _ _ tree => exact tree

theorem declarationBody : Produces "funcdecl_body" [.t_funcdecl] .t_funcbody := by
  apply unary r293
  intro d layout hd _
  cases layout hd with
  | intro _ _ _ _ body => exact body

theorem declaredName : Produces "funcdecl_name" [.t_funcdecl] .t_string := by
  apply unary r294
  intro d layout ok _
  cases layout ok with
  | intro _ _ name _ _ => exact name

theorem declaredParams : Produces "funcdecl_parameters" [.t_funcdecl] (.seq .t_string) := by
  apply unary r295
  intro d layout ok
  cases layout ok with
  | intro _ _ _ params _ =>
    obtain ⟨args,rfl,names⟩ := params
    exact nameList names

theorem declaration (n params b : T) (name : Stable .t_string n)
    (args : Stable (.seq .t_string) params) (body : Stable .t_funcbody b) :
    Stable .t_funcdecl (.node "funcdecl_intro" [n,params,b]) := by
  intro ok
  have ready := goodArgs ok
  exact Declaration.intro n params (name (Site.first ready))
    (parameters args (Site.first (Site.rest ready))) (body (Site.first (Site.rest (Site.rest ready))))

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
    | statement _ _ => cases eq
    | function n args name params body =>
      have same := Option.some.inj eq
      rw [←same]
      exact fun _ => Declaration.intro n args name params body

end JsProof.JSCert.Typed.Stored
