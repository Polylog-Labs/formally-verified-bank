// SPDX-License-Identifier: MIT
pragma solidity 0.8.24;

/// @dev This bank accepts ERC-20s that return a boolean and transfer exact amounts.
interface IERC20 {
    function transferFrom(address from, address to, uint256 amount) external returns (bool);
    function transfer(address to, uint256 amount) external returns (bool);
}

contract Bank {
    IERC20 public token;
    mapping(address => uint256) public balances;
    uint256 public totalDeposits;

    uint256 private entered;

    modifier nonReentrant() {
        require(entered == 0);
        entered = 1;
        _;
        entered = 0;
    }

    constructor(IERC20 asset) {
        token = asset;
    }

    function deposit(uint256 amount) external nonReentrant {
        require(token.transferFrom(msg.sender, address(this), amount));
        balances[msg.sender] += amount;
        totalDeposits += amount;
    }

    function withdraw(uint256 amount) external nonReentrant {
        require(amount <= balances[msg.sender]);
        balances[msg.sender] -= amount;
        totalDeposits -= amount;
        require(token.transfer(msg.sender, amount));
    }
}
