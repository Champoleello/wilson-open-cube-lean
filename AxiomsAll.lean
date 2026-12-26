import P4Uniform.Band
import P4Uniform.Band2
import P4Uniform.BandOut
import P4Uniform.BandW
import P4Uniform.Bridge
import P4Uniform.ChDet
import P4Uniform.ChHaar
import P4Uniform.ChLin
import P4Uniform.ChMap
import P4Uniform.ChMode
import P4Uniform.ChOcc
import P4Uniform.ChOrb
import P4Uniform.ChReg
import P4Uniform.ChRem
import P4Uniform.ChRot
import P4Uniform.ChUniq
import P4Uniform.ChVol
import P4Uniform.Comparison
import P4Uniform.CorFive
import P4Uniform.CorW
import P4Uniform.Cube
import P4Uniform.Curl
import P4Uniform.Curl3
import P4Uniform.Curl3b
import P4Uniform.Cut
import P4Uniform.Eigen
import P4Uniform.EntAvg
import P4Uniform.EntBase
import P4Uniform.EntComp
import P4Uniform.EntCut
import P4Uniform.EntFlow
import P4Uniform.EntGap
import P4Uniform.EntGauss
import P4Uniform.EntLimit
import P4Uniform.EntModel
import P4Uniform.EntOne
import P4Uniform.EntP4
import P4Uniform.EntShift
import P4Uniform.EntSmall
import P4Uniform.EntSmooth
import P4Uniform.EntStep
import P4Uniform.ExCub
import P4Uniform.ExGau
import P4Uniform.ExNorm
import P4Uniform.ExSup
import P4Uniform.Fibre
import P4Uniform.FormK
import P4Uniform.FormulaOneOp
import P4Uniform.GExt
import P4Uniform.GField
import P4Uniform.GLine
import P4Uniform.GMin
import P4Uniform.GNewton
import P4Uniform.GNorm
import P4Uniform.GQuat
import P4Uniform.GSob
import P4Uniform.GSup
import P4Uniform.GThm
import P4Uniform.Gap
import P4Uniform.GapFormula
import P4Uniform.GauS
import P4Uniform.GauT
import P4Uniform.GauW
import P4Uniform.Group
import P4Uniform.Haar
import P4Uniform.Hermite
import P4Uniform.Insertion
import P4Uniform.Invariant
import P4Uniform.KEnd
import P4Uniform.Kernel
import P4Uniform.KernelOp
import P4Uniform.KnCub
import P4Uniform.KnDen
import P4Uniform.KnExp
import P4Uniform.KnForm
import P4Uniform.KnFun
import P4Uniform.KnGau
import P4Uniform.KnInt
import P4Uniform.KnLnk
import P4Uniform.KnPt
import P4Uniform.KnRel
import P4Uniform.KnSur
import P4Uniform.KnTail
import P4Uniform.KnWord
import P4Uniform.Laplace
import P4Uniform.Lift
import P4Uniform.LowMode
import P4Uniform.Main
import P4Uniform.Mehler
import P4Uniform.MehlerForm
import P4Uniform.Mixed
import P4Uniform.Modes
import P4Uniform.Normalizer
import P4Uniform.OpNorm
import P4Uniform.Pair
import P4Uniform.Perron
import P4Uniform.Probe
import P4Uniform.RelForm
import P4Uniform.RelTwo
import P4Uniform.Scalar
import P4Uniform.Schur
import P4Uniform.Second
import P4Uniform.SpAbs
import P4Uniform.SpG
import P4Uniform.SpM
import P4Uniform.Spectral
import P4Uniform.Strips
import P4Uniform.Taylor
import P4Uniform.Third
import P4Uniform.TopEig
import P4Uniform.Transfer
import P4Uniform.Transport
import P4Uniform.Tree
import P4Uniform.WNum
import P4Uniform.WPk
import P4Uniform.WSp
import P4Uniform.WThm
import P4Uniform.Wilson
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array Name := #[]
  let mut all : NameSet := {}
  for i in [0:env.header.moduleNames.size] do
    if (`P4Uniform).isPrefixOf env.header.moduleNames[i]! then
      for c in env.header.moduleData[i]!.constNames do
        n := n + 1
        let ax ← liftCoreM (collectAxioms c)
        for a in ax do
          all := all.insert a
          unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do bad := bad.push c
  logInfo (toString n ++ " constants; axioms " ++ toString all.toList ++ "; exceptions " ++ toString bad.toList)
