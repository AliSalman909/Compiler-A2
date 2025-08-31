#include <iostream>
#include <fstream>
#include <vector>
#include <set>
#include <string>
#include <algorithm>
#include <cctype>
#include <map>

#define MAX_SYMBOLS 50
#include <iomanip>



// Data structure to represent a production
struct Production {
    char lhs;
    std::vector<std::string> rhs;

    // Constructor to ensure lhs is initialized
    Production() : lhs('\0') {}
    Production(char left, std::vector<std::string> right) : lhs(left), rhs(right) {}
};

// Data structures for FIRST and FOLLOW sets
std::vector<std::set<char>> firstSets(26);
std::vector<std::set<char>> followSets(26);

// Global variables
std::vector<Production> grammar;
std::vector<char> nonTerminals;

// Function prototypes
void readGrammar(const char* filename);
void writeUpdatedGrammar(const char* filename);
void computeFirstSets();
void computeFollowSets();
void computeFirst(char symbol);
void computeFollow(char symbol);
void displayGrammar();
void displayFirstSets();
void displayFollowSets();
void removeLeftRecursion();
bool isNonTerminal(char symbol);
void addToSet(std::set<char>& set, char symbol);
void splitProductions(const std::string& rhs, std::vector<std::string>& parts);
char generateNewNonTerminal();

char generateNewNonTerminal() {
    static char nextNT = 'Z';  // Start from 'X' to avoid conflicts
    while (std::find(nonTerminals.begin(), nonTerminals.end(), nextNT) != nonTerminals.end()) {
        nextNT--;
        if (nextNT < 'A') {  // If we run out of uppercase letters, show error
            std::cerr << "Error: Exceeded available uppercase non-terminals.\n";
            exit(1);
        }
    }
    nextNT--;

    return nextNT;
}


void removeLeftFactoring() {
    bool changed = true;

    while (changed) {
        changed = false;
        std::vector<Production> newGrammar;

        for (auto& prod : grammar) {
            std::map<std::string, std::vector<std::string>> groupedRHS;

            // Step 1: Expand non-terminals in RHS (indirect left factoring)
            for (std::string rhs : prod.rhs) {
                if (isNonTerminal(rhs[0])) {
                    for (auto& subProd : grammar) {
                        if (subProd.lhs == rhs[0]) {
                            groupedRHS[subProd.rhs[0]].push_back(subProd.rhs[0] + rhs.substr(1));
                        }
                    }
                }
                else {
                    groupedRHS[rhs.substr(0, 1)].push_back(rhs);
                }
            }

            // Step 2: Apply left factoring if needed
            if (groupedRHS.size() < prod.rhs.size()) {
                changed = true; // Keep applying until no more changes
                char newNT = generateNewNonTerminal();
                nonTerminals.push_back(newNT);

                std::vector<std::string> newProdRHS;
                for (auto& entry : groupedRHS) {
                    if (entry.second.size() == 1) {
                        newProdRHS.push_back(entry.second[0]);
                    }
                    else {
                        newProdRHS.push_back(entry.first + newNT);
                        std::vector<std::string> factoredRHS;
                        for (const std::string& str : entry.second) {
                            factoredRHS.push_back(str.substr(1));
                        }
                        newGrammar.push_back({ newNT, factoredRHS });
                    }
                }
                newGrammar.push_back({ prod.lhs, newProdRHS });
            }
            else {
                newGrammar.push_back(prod);
            }
        }
        grammar = newGrammar;
    }
}
// LL(1) Parsing Table
std::map<char, std::map<char, std::string>> parsingTable;

void generateLL1ParsingTable() {
    parsingTable.clear();

    for (const auto& prod : grammar) {
        char A = prod.lhs;
        for (const std::string& alpha : prod.rhs) {
            std::set<char> firstAlpha;

            // Compute FIRST(α)
            if (!alpha.empty()) {
                if (isNonTerminal(alpha[0])) {
                    firstAlpha = firstSets[alpha[0] - 'A'];
                }
                else {
                    firstAlpha.insert(alpha[0]);
                }
            }

            // Add A → α in table[A, X] for every X in FIRST(α)
            for (char X : firstAlpha) {
                if (X != 'e') {
                    if (parsingTable[A][X].empty()) {
                        parsingTable[A][X] = alpha;
                    }
                    else {
                        std::cerr << "Error: Grammar is not LL(1), conflict at Table["
                            << A << ", " << X << "]\n";
                    }
                }
            }

            // If FIRST(α) contains ε, add A → α for every Y in FOLLOW(A)
            if (firstAlpha.count('e')) {
                for (char Y : followSets[A - 'A']) {
                    if (parsingTable[A][Y].empty()) {
                        parsingTable[A][Y] = alpha;
                    }
                    else {
                        std::cerr << "Error: Grammar is not LL(1), conflict at Table["
                            << A << ", " << Y << "]\n";
                    }
                }
            }
        }
    }
}

// Function to display LL(1) Parsing Table
void displayParsingTable() {
    std::cout << "\nLL(1) Parsing Table:\n";
    std::cout << std::setw(10) << "NT | ";

    // Collect all terminals
    std::set<char> terminals;
    for (const auto& row : parsingTable) {
        for (const auto& col : row.second) {
            terminals.insert(col.first);
        }
    }
    terminals.insert('$'); // Include end-of-input symbol

    // Print header
    for (char terminal : terminals) {
        std::cout << std::setw(5) << terminal << " ";
    }
    std::cout << "\n------------------------------------------------------\n";

    // Print table rows
    for (const auto& row : parsingTable) {
        char A = row.first;
        std::cout << std::setw(5) << A << " | ";
        for (char terminal : terminals) {
            if (parsingTable[A][terminal].empty()) {
                std::cout << std::setw(5) << "-" << " ";
            }
            else {
                std::cout << std::setw(5) << A << "->" << parsingTable[A][terminal] << " ";
            }
        }
        std::cout << std::endl;
    }
}

bool isAmbiguous() {
    for (const auto& prod : grammar) {
        char A = prod.lhs;
        std::set<char> firstUnion;

        for (const std::string& alpha : prod.rhs) {
            std::set<char> firstAlpha;

            // Compute FIRST(α)
            if (!alpha.empty()) {
                if (isNonTerminal(alpha[0])) {
                    firstAlpha = firstSets[alpha[0] - 'A'];
                }
                else {
                    firstAlpha.insert(alpha[0]);
                }
            }

            // Check for overlap with previous FIRST sets
            for (char X : firstAlpha) {
                if (firstUnion.count(X)) {
                    std::cerr << "Ambiguity detected: Overlapping FIRST sets for " << A << " and " << X << "\n";
                    return true;
                }
                firstUnion.insert(X);
            }

            // If FIRST(α) contains ε, check for overlap with FOLLOW(A)
            if (firstAlpha.count('e')) {
                for (char Y : followSets[A - 'A']) {
                    if (firstUnion.count(Y)) {
                        std::cerr << "Ambiguity detected: Overlapping FIRST and FOLLOW sets for " << A << " and " << Y << "\n";
                        return true;
                    }
                }
            }
        }
    }
    return false;
}



int main() {
    readGrammar("C:\\Users\\Ali's HP\\Desktop\\22i0894-22i1175-E\\cfg.txt");

    std::cout << "Original Grammar:\n";
    displayGrammar();

    removeLeftRecursion();
    std::cout << "\nGrammar after removing left recursion: (saved to another txt called 'updated.txt'):\n";
    displayGrammar();
    writeUpdatedGrammar("C:\\Users\\Ali's HP\\Desktop\\22i0894-22i1175-E\\updated.txt");

    // Re-read the updated grammar
    grammar.clear();
    nonTerminals.clear();
    readGrammar("C:\\Users\\Ali's HP\\Desktop\\22i0894-22i1175-E\\updated.txt");

    removeLeftFactoring();
    std::cout << "\nGrammar after removing left factoring (saved to another txt called 'factored.txt'):\n";
    displayGrammar();
    writeUpdatedGrammar("C:\\Users\\Ali's HP\\Desktop\\22i0894-22i1175-E\\factored.txt");

    // Re-read factored grammar for FIRST and FOLLOW sets
    grammar.clear();
    nonTerminals.clear();
    readGrammar("C:\\Users\\Ali's HP\\Desktop\\22i0894-22i1175-E\\factored.txt");

    computeFirstSets();
    std::cout << "\nFIRST Sets:\n";
    displayFirstSets();

    computeFollowSets();
    std::cout << "\nFOLLOW Sets:\n";
    displayFollowSets();

    

    generateLL1ParsingTable();
    displayParsingTable();

    return 0;
}


void readGrammar(const char* filename) {
    std::ifstream file(filename);
    if (!file) {
        std::cerr << "Error opening file: " << filename << "\n";
        exit(1);
    }

    std::string line;
    while (std::getline(file, line)) {
        if (line.empty()) continue;

        // Remove spaces from the line
        line.erase(std::remove(line.begin(), line.end(), ' '), line.end());

        Production prod;
        prod.lhs = line[0]; // First character is LHS
        std::string rhs = line.substr(3); // Skip "->"

        splitProductions(rhs, prod.rhs);
        grammar.push_back(prod);

        if (std::find(nonTerminals.begin(), nonTerminals.end(), prod.lhs) == nonTerminals.end()) {
            nonTerminals.push_back(prod.lhs);
        }
    }
    file.close();
}



void removeLeftRecursion() {
    std::vector<Production> newGrammar;
    std::vector<char> newNonTerminals;
    std::vector<Production> updatedGrammar;

    for (size_t i = 0; i < nonTerminals.size(); i++) {
        char Ai = nonTerminals[i];

        // Step 1: Remove indirect left recursion
        for (size_t j = 0; j < i; j++) {
            char Aj = nonTerminals[j];

            std::vector<std::string> newRHS;
            for (const std::string& rhs : grammar[i].rhs) {
                if (!rhs.empty() && rhs[0] == Aj) {
                    for (const std::string& Aj_rhs : grammar[j].rhs) {
                        newRHS.push_back(Aj_rhs + rhs.substr(1));
                    }
                }
                else {
                    newRHS.push_back(rhs);
                }
            }
            grammar[i].rhs = newRHS;
        }

        // Step 2: Check for direct left recursion
        std::vector<std::string> alpha, beta;
        for (const std::string& rhs : grammar[i].rhs) {
            if (!rhs.empty() && rhs[0] == Ai) {
                alpha.push_back(rhs.substr(1)); // Remove Ai
            }
            else {
                beta.push_back(rhs);
            }
        }

        // Step 3: Remove direct left recursion if found
        if (!alpha.empty()) {
            char Ai_dash = generateNewNonTerminal();
            newNonTerminals.push_back(Ai_dash);

            // A → βA'
            std::vector<std::string> newRhsA;
            for (const std::string& b : beta) {
                newRhsA.push_back(b + Ai_dash);
            }
            updatedGrammar.push_back({ Ai, newRhsA });

            // A' → αA' | ε
            std::vector<std::string> newRhsA_dash;
            for (const std::string& a : alpha) {
                newRhsA_dash.push_back(a + Ai_dash);
            }
            newRhsA_dash.push_back("e"); // Add ε (epsilon)
            newGrammar.push_back({ Ai_dash, newRhsA_dash });
        }
        else {
            updatedGrammar.push_back(grammar[i]); // Keep unchanged if no recursion
        }
    }

    // Update the grammar
    grammar = updatedGrammar;
    for (const auto& prod : newGrammar) {
        grammar.push_back(prod);
        nonTerminals.push_back(prod.lhs);
    }
}


// Function to write updated grammar to a file
void writeUpdatedGrammar(const char* filename) {
    std::ofstream file(filename);
    if (!file) {
        std::cerr << "Error opening file to write: " << filename << "\n";
        exit(1);
    }

    for (const auto& prod : grammar) {
        file << prod.lhs << " -> ";
        for (size_t i = 0; i < prod.rhs.size(); i++) {
            file << prod.rhs[i];
            if (i < prod.rhs.size() - 1) file << " | ";
        }
        file << std::endl;
    }
    file.close();
}

// Compute FIRST sets
void computeFirstSets() {
    for (char nt : nonTerminals) {
        computeFirst(nt);
    }
}

void computeFirst(char symbol) {
    if (!isNonTerminal(symbol)) {
        addToSet(firstSets[symbol - 'A'], symbol);
        return;
    }

    for (const auto& prod : grammar) {
        if (prod.lhs == symbol) {  // Process only relevant productions
            for (const auto& rhs : prod.rhs) {  // Handle multiple alternatives (A → α | β | γ)
                bool epsilonFound = true;

                for (char c : rhs) {  // Process each symbol in the production
                    if (!isNonTerminal(c)) {
                        addToSet(firstSets[symbol - 'A'], c);
                        epsilonFound = false;
                        break;
                    }

                    computeFirst(c);  // Recursive call for non-terminal
                    for (char fs : firstSets[c - 'A']) {
                        if (fs != 'e') addToSet(firstSets[symbol - 'A'], fs);
                    }

                    if (firstSets[c - 'A'].find('e') == firstSets[c - 'A'].end()) {
                        epsilonFound = false;
                        break;
                    }
                }

                if (epsilonFound) addToSet(firstSets[symbol - 'A'], 'e');
            }
        }
    }
}


// Compute FOLLOW sets
void computeFollowSets() {
    addToSet(followSets[grammar[0].lhs - 'A'], '$');
    for (char nt : nonTerminals) {
        computeFollow(nt);
    }
}

// Compute FOLLOW set for a given symbol
void computeFollow(char symbol) {
    size_t index = symbol - 'A';
    for (const auto& prod : grammar) {
        for (const auto& rhs : prod.rhs) {
            for (size_t i = 0; i < rhs.length(); i++) {
                if (rhs[i] == symbol) {
                    if (i + 1 < rhs.length()) {
                        char nextSymbol = rhs[i + 1];
                        if (!isNonTerminal(nextSymbol)) {
                            addToSet(followSets[index], nextSymbol);
                        }
                        else {
                            for (char fs : firstSets[nextSymbol - 'A']) {
                                if (fs != 'e') addToSet(followSets[index], fs);
                            }
                            if (firstSets[nextSymbol - 'A'].count('e')) {
                                for (char fs : followSets[prod.lhs - 'A']) {
                                    addToSet(followSets[index], fs);
                                }
                            }
                        }
                    }
                    else {
                        for (char fs : followSets[prod.lhs - 'A']) {
                            addToSet(followSets[index], fs);
                        }
                    }
                }
            }
        }
    }
}

// Utility functions
bool isNonTerminal(char symbol) {
    return std::isupper(symbol);
}

void addToSet(std::set<char>& set, char symbol) {
    set.insert(symbol);
}

void splitProductions(const std::string& rhs, std::vector<std::string>& parts) {
    std::string clean_rhs = rhs;
    clean_rhs.erase(std::remove(clean_rhs.begin(), clean_rhs.end(), ' '), clean_rhs.end()); // Remove spaces

    size_t start = 0, end;
    while ((end = clean_rhs.find('|', start)) != std::string::npos) {
        parts.push_back(clean_rhs.substr(start, end - start));
        start = end + 1;
    }
    parts.push_back(clean_rhs.substr(start));
}


void displayGrammar() {
    for (const auto& prod : grammar) {
        std::cout << prod.lhs << " -> ";
        for (size_t i = 0; i < prod.rhs.size(); i++) {
            std::cout << prod.rhs[i];
            if (i < prod.rhs.size() - 1) std::cout << " | ";
        }
        std::cout << std::endl;
    }
}


// Display FIRST sets
void displayFirstSets() {
    for (char nt : nonTerminals) {
        std::cout << nt << " -> { ";
        for (char s : firstSets[nt - 'A']) {
            std::cout << s << " ";
        }
        std::cout << "}\n";
    }
}

// Display FOLLOW sets
void displayFollowSets() {
    for (char nt : nonTerminals) {
        std::cout << nt << " -> { ";
        for (char s : followSets[nt - 'A']) {
            std::cout << s << " ";
        }
        std::cout << "}\n";
    }
}