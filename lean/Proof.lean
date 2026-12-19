/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.BlockSpectrum
public import Proof.ComparisonAllowance
public import Proof.EndpointReduction
public import Proof.Main
public import Proof.OrderTwo
public import Proof.NearestInteger
public import Proof.RayleighBounds
public import Proof.SpectralSupport

public import Proof.RayleighEquality
public import Proof.EntryPerturbation
public import Proof.NoTies
public import Proof.CutStructure
public import Proof.FrobeniusBounds
public import Proof.SignConjugation
public import Proof.RankTwoTrace
public import Proof.ThreeVertexLoss
public import Proof.SymmetricInterval
public import Proof.TwoCliquesIdentity
public import Proof.CliqueJoinIdentity

public import Proof.BinaryComplement
public import Proof.BlockCompressions
public import Proof.BlockExclusions
public import Proof.CliqueJoinSpectrum
public import Proof.InterlacingLists
public import Proof.KernelLowerBound
public import Proof.MasterInequality
public import Proof.PerronNormalization
public import Proof.PerronRemainder
public import Proof.PerronVector
public import Proof.PlaneInterlacing
public import Proof.PositiveStructure
public import Proof.ResolventBounds
public import Proof.ResolventGain
public import Proof.ResolventPositive
public import Proof.ThreeSpectrum
public import Proof.ThresholdWords
public import Proof.TwoCliqueSpectrum
public import Proof.WeightedCompression
public import Proof.WordExchange
public import Proof.WordEndpoints
public import Proof.PositiveNormalization
public import Proof.CliquePressure
public import Proof.RunResolvents

public import Proof.ComponentConstraints
public import Proof.CompressionMoments
public import Proof.Defs
public import Proof.DeterminantSecant
public import Proof.DifferingRows
public import Proof.EigenvalueLists
public import Proof.ExchangePressure
public import Proof.MatrixData
public import Proof.MatrixMaster
public import Proof.MixedCompression
public import Proof.MixedIncidence
public import Proof.MixedMiddle
public import Proof.MixedPolynomials
public import Proof.MixedSpectra
public import Proof.NegatedMoments
public import Proof.NegativeMargins
public import Proof.NegativeNecessary
public import Proof.NoncliqueCost
public import Proof.NoncliqueSlack
public import Proof.NonpositiveScalarClosure
public import Proof.OrderedMinmax
public import Proof.PaddedLists
public import Proof.PaddedStrongLoss
public import Proof.PerronOverlap
public import Proof.PrincipalCompression
public import Proof.PrincipalLower
public import Proof.RankOneComplement
public import Proof.RankOneDeterminant
public import Proof.RankOneInterlacing
public import Proof.ReplacementBottom
public import Proof.SmallCompressions
public import Proof.SmallSpectralBounds
public import Proof.SpectralCoordinates
public import Proof.SpectralDeterminant
public import Proof.SpectralScaling
public import Proof.StrongInterlacing

public import Proof.ExchangeSpacing

public import Proof.WordDomains

public import Proof.ExchangeUIU

public import Proof.PerronRestriction

public import Proof.NegativeClasses
public import Proof.NegativeSplit
public import Proof.NegativeAssembly
public import Proof.CliqueComponent
public import Proof.NonpositiveBranch
public import Proof.BranchAssembly
public import Proof.WeightedReplacement
public import Proof.SignSetRoots
public import Proof.ReplacementScalars
public import Proof.ZeroSumCase
public import Proof.PositiveSignEquations
public import Proof.PositiveMaximizerSigns
public import Proof.PositiveSidePressure
public import Proof.ReplacementTwoCliques
public import Proof.NegativeSideMass
public import Proof.ZeroSumReplacement
public import Proof.PositiveCases
public import Proof.CrossingPositivity
public import Proof.MaskedResolvent
public import Proof.ZeroSumCosts
public import Proof.PositiveSumCosts
public import Proof.ReplacementGain
public import Proof.CostSplit
public import Proof.TwoCliqueGain
public import Proof.DeficitBound
public import Proof.ZeroSumGain
public import Proof.ReplacementDeficit
public import Proof.SquareTransfer
public import Proof.LargeFirstComponent
public import Proof.ExceptionalPair
public import Proof.SecondComponentPressure
public import Proof.MomentBounds
public import Proof.RemainingComponent
public import Proof.SecondComponentLocation
public import Proof.ResolventMoments
public import Proof.LargeCase
public import Proof.PatternSplit
public import Proof.FirstComponent
public import Proof.ExteriorSaving
public import Proof.FirstComponentSaving
public import Proof.FirstComponentCases
public import Proof.SecondComponent
public import Proof.PositiveAssembly
public import Proof.JoinSize
public import Proof.WordCostSign
public import Proof.WordExchangeStep
public import Proof.WordReduction
public import Proof.RunKernel
public import Proof.MaximizerWord
public import Proof.JoinExtension
public import Proof.FullJoin

/-! Completed SP-08 support lemmas. The nonpositive branch `-1<a≤0` is closed for `n ≥ 3`;
the positive branch is still open. -/
